"""Dawnr's local model gateway and provider configuration.

The gateway keeps Dawnr's model callers on one local OpenAI-compatible
interface. Provider adapters translate that interface to configured model
services; credentials are read from the environment, never stored in config.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import sys
import tempfile
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from typing import Protocol
from urllib.error import HTTPError, URLError
from urllib.parse import urlsplit
from urllib.request import Request, urlopen


CONFIG_NAME = "providers.json"
MAX_CONFIG_BYTES = 1 << 20
MAX_REQUEST_BYTES = 2 << 20
ROLES = ("assistant", "writer", "reference")
NAME_RE = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.-]{0,63}\Z")
ENV_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*\Z")


class ProviderConfigError(ValueError):
    pass


@dataclass(frozen=True)
class Profile:
    name: str
    adapter: str
    base_url: str
    model: str
    api_key_env: str | None
    context_tokens: int


class ProviderAdapter(Protocol):
    name: str

    def complete(self, profile: Profile, body: dict, environ: dict[str, str]) -> dict: ...

    def list_models(self, profile: Profile, environ: dict[str, str]) -> list[str]: ...


def _request_json(url: str, method: str, body: dict | None, headers: dict[str, str]) -> dict:
    data = json.dumps(body).encode("utf-8") if body is not None else None
    request = Request(url, data=data, headers=headers, method=method)
    try:
        with urlopen(request, timeout=30 if method == "GET" else 1800) as response:
            payload = json.loads(response.read())
    except HTTPError as error:
        error.close()
        raise ProviderHTTPError(error.code) from None
    except (URLError, TimeoutError, OSError):
        raise ProviderConnectionError from None
    except (UnicodeDecodeError, json.JSONDecodeError):
        raise ProviderResponseError from None
    if not isinstance(payload, dict):
        raise ProviderResponseError
    return payload


def _api_key(profile: Profile, environ: dict[str, str]) -> str | None:
    if not profile.api_key_env:
        return None
    key = environ.get(profile.api_key_env)
    if not key:
        raise ProviderConfigError(f"environment variable {profile.api_key_env} is not set")
    return key


def _openai_headers(profile: Profile, environ: dict[str, str]) -> dict[str, str]:
    headers = {"Content-Type": "application/json"}
    key = _api_key(profile, environ)
    if key:
        headers["Authorization"] = "Bearer " + key
    return headers


class OpenAICompatible:
    name = "openai-compatible"

    @staticmethod
    def endpoint(base_url: str) -> str:
        root = base_url.rstrip("/")
        if root.endswith(("/v1", "/openai")):
            return root + "/chat/completions"
        return root + "/v1/chat/completions"

    @staticmethod
    def models_endpoint(base_url: str) -> str:
        root = base_url.rstrip("/")
        if root.endswith(("/v1", "/openai")):
            return root + "/models"
        return root + "/v1/models"

    def complete(self, profile: Profile, body: dict, environ: dict[str, str]) -> dict:
        request_body = dict(body)
        request_body["model"] = profile.model
        request_body.pop("cache_prompt", None)
        if any(request_body.get(key) for key in
               ("grammar", "structured_outputs", "chat_template_kwargs",
                "reasoning_budget_tokens", "reasoning_budget_message")):
            raise ProviderConfigError(
                "the OpenAI-compatible adapter does not translate llama.cpp grammar or reasoning controls; configure an adapter that supports them")
        payload = _request_json(self.endpoint(profile.base_url), "POST", request_body,
                                _openai_headers(profile, environ))
        if (not isinstance(payload, dict) or not isinstance(payload.get("choices"), list) or not payload["choices"]
                or not isinstance(payload["choices"][0], dict)
                or not isinstance(payload["choices"][0].get("message"), dict)):
            raise ProviderResponseError
        return payload

    def list_models(self, profile: Profile, environ: dict[str, str]) -> list[str]:
        payload = _request_json(self.models_endpoint(profile.base_url), "GET", None,
                                _openai_headers(profile, environ))
        data = payload.get("data")
        if not isinstance(data, list):
            raise ProviderResponseError
        models = [item["id"] for item in data
                  if isinstance(item, dict) and isinstance(item.get("id"), str)]
        if len(models) != len(data):
            raise ProviderResponseError
        return models


class Anthropic:
    name = "anthropic"
    _request_fields = {"messages", "temperature", "top_p", "max_tokens", "max_completion_tokens",
                       "tools", "tool_choice", "response_format", "stop", "stream", "cache_prompt"}

    @staticmethod
    def _content_text(content: object) -> str:
        if not isinstance(content, str):
            raise ProviderConfigError("the Anthropic adapter currently supports text message content only")
        return content

    @classmethod
    def _messages(cls, messages: object) -> tuple[str | None, list[dict]]:
        if not isinstance(messages, list) or not messages:
            raise ProviderConfigError("messages must be a nonempty array")
        systems: list[str] = []
        result: list[dict] = []
        for message in messages:
            if not isinstance(message, dict):
                raise ProviderConfigError("each message must be an object")
            role = message.get("role")
            allowed = {"role", "content"}
            if role == "assistant":
                allowed.add("tool_calls")
            elif role == "tool":
                allowed.add("tool_call_id")
            if set(message) - allowed:
                raise ProviderConfigError(f"the Anthropic adapter cannot translate fields on a {role!r} message")
            content = message.get("content")
            if role in ("system", "developer"):
                systems.append(cls._content_text(content))
                continue
            if role == "tool":
                tool_id = message.get("tool_call_id")
                if not isinstance(tool_id, str) or not tool_id:
                    raise ProviderConfigError("tool messages need a tool_call_id")
                blocks = [{"type": "tool_result", "tool_use_id": tool_id,
                           "content": cls._content_text(content)}]
                target_role = "user"
            elif role in ("user", "assistant"):
                target_role = role
                text = cls._content_text(content) if content is not None else ""
                blocks = [{"type": "text", "text": text}] if text else []
                calls = message.get("tool_calls", [])
                if not isinstance(calls, list):
                    raise ProviderConfigError("assistant tool_calls must be an array")
                for call in calls:
                    if (not isinstance(call, dict) or call.get("type") != "function"
                            or not isinstance(call.get("id"), str)
                            or not isinstance(call.get("function"), dict)):
                        raise ProviderConfigError("assistant tool calls need an id and function")
                    function = call["function"]
                    name, arguments = function.get("name"), function.get("arguments")
                    if not isinstance(name, str) or not isinstance(arguments, str):
                        raise ProviderConfigError("tool calls need a function name and JSON arguments")
                    try:
                        parsed_arguments = json.loads(arguments)
                    except json.JSONDecodeError:
                        raise ProviderConfigError("tool call arguments must be valid JSON") from None
                    if not isinstance(parsed_arguments, dict):
                        raise ProviderConfigError("tool call arguments must be a JSON object")
                    blocks.append({"type": "tool_use", "id": call["id"], "name": name,
                                   "input": parsed_arguments})
            else:
                raise ProviderConfigError(f"the Anthropic adapter cannot translate message role {role!r}")
            if not blocks:
                continue
            if result and result[-1]["role"] == target_role:
                result[-1]["content"].extend(blocks)
            else:
                result.append({"role": target_role, "content": blocks})
        if not result:
            raise ProviderConfigError("messages must contain at least one user or assistant turn")
        return ("\n\n".join(systems) if systems else None), result

    @staticmethod
    def _tools(tools: object) -> list[dict]:
        if tools is None:
            return []
        if not isinstance(tools, list):
            raise ProviderConfigError("tools must be an array")
        converted = []
        for tool in tools:
            function = tool.get("function") if isinstance(tool, dict) else None
            if (not isinstance(function, dict) or not isinstance(function.get("name"), str)
                    or not isinstance(function.get("description", ""), str)
                    or not isinstance(function.get("parameters", {}), dict)):
                raise ProviderConfigError("Anthropic tools must use OpenAI function definitions with JSON Schema parameters")
            converted.append({"name": function["name"], "description": function.get("description", ""),
                              "input_schema": function.get("parameters", {"type": "object", "properties": {}})})
        return converted

    @staticmethod
    def _tool_choice(choice: object) -> dict | None:
        if choice is None or choice == "auto":
            return {"type": "auto"} if choice == "auto" else None
        if choice == "none":
            return None
        if choice == "required":
            return {"type": "any"}
        if isinstance(choice, dict):
            function = choice.get("function")
            if choice.get("type") == "function" and isinstance(function, dict) and isinstance(function.get("name"), str):
                return {"type": "tool", "name": function["name"]}
        raise ProviderConfigError("the Anthropic adapter cannot translate this tool_choice")

    @staticmethod
    def _schema(response_format: object) -> dict | None:
        if response_format is None:
            return None
        if not isinstance(response_format, dict):
            raise ProviderConfigError("response_format must be an object")
        if response_format.get("type") == "json_object":
            raise ProviderConfigError("Anthropic structured output requires a JSON Schema response_format")
        schema_spec = response_format.get("json_schema")
        if response_format.get("type") != "json_schema" or not isinstance(schema_spec, dict):
            raise ProviderConfigError("the Anthropic adapter supports response_format.type=json_schema only")
        schema = schema_spec.get("schema")
        if not isinstance(schema, dict):
            raise ProviderConfigError("response_format.json_schema.schema must be an object")
        return {"type": "json_schema", "schema": schema}

    @staticmethod
    def _normalize(profile: Profile, payload: dict) -> dict:
        blocks = payload.get("content")
        if not isinstance(blocks, list):
            raise ProviderResponseError
        text_parts, calls = [], []
        for block in blocks:
            if not isinstance(block, dict):
                raise ProviderResponseError
            if block.get("type") == "text" and isinstance(block.get("text"), str):
                text_parts.append(block["text"])
            elif block.get("type") == "tool_use":
                if (not isinstance(block.get("id"), str) or not isinstance(block.get("name"), str)
                        or not isinstance(block.get("input"), dict)):
                    raise ProviderResponseError
                calls.append({"id": block["id"], "type": "function",
                              "function": {"name": block["name"],
                                           "arguments": json.dumps(block["input"], separators=(",", ":"))}})
            else:
                raise ProviderResponseError
        usage = payload.get("usage", {})
        if not isinstance(usage, dict):
            raise ProviderResponseError
        prompt_tokens, completion_tokens = usage.get("input_tokens", 0), usage.get("output_tokens", 0)
        if (type(prompt_tokens) is not int or prompt_tokens < 0
                or type(completion_tokens) is not int or completion_tokens < 0):
            raise ProviderResponseError
        stop = payload.get("stop_reason")
        if stop not in (None, "end_turn", "stop_sequence", "max_tokens", "tool_use", "refusal"):
            raise ProviderResponseError
        finish_reason = {"max_tokens": "length", "tool_use": "tool_calls"}.get(stop, "stop")
        message = {"role": "assistant", "content": "".join(text_parts) or None}
        if calls:
            message["tool_calls"] = calls
        return {"id": payload.get("id", ""), "object": "chat.completion", "created": 0,
                "model": profile.model,
                "choices": [{"index": 0, "message": message, "finish_reason": finish_reason}],
                "usage": {"prompt_tokens": prompt_tokens, "completion_tokens": completion_tokens,
                          "total_tokens": prompt_tokens + completion_tokens}}

    def complete(self, profile: Profile, body: dict, environ: dict[str, str]) -> dict:
        unsupported = set(body) - self._request_fields - {"model"}
        if unsupported:
            raise ProviderConfigError(
                "the Anthropic adapter cannot translate request fields: " + ", ".join(sorted(unsupported)))
        if body.get("stream"):
            raise ProviderConfigError("streaming is not supported by this gateway")
        if "max_tokens" in body and "max_completion_tokens" in body:
            raise ProviderConfigError("supply only one output token limit")
        messages, translated = self._messages(body.get("messages"))
        tools = [] if body.get("tool_choice") == "none" else self._tools(body.get("tools"))
        max_tokens = body.get("max_tokens", body.get("max_completion_tokens", 1024))
        if type(max_tokens) is not int or max_tokens < 1:
            raise ProviderConfigError("max_tokens must be a positive integer")
        request_body = {"model": profile.model, "messages": translated,
                        "max_tokens": max_tokens}
        if "temperature" in body:
            request_body["temperature"] = body["temperature"]
        if "top_p" in body:
            request_body["top_p"] = body["top_p"]
        if messages:
            request_body["system"] = messages
        if tools:
            request_body["tools"] = tools
            choice = self._tool_choice(body.get("tool_choice", "auto"))
            if choice:
                request_body["tool_choice"] = choice
        elif body.get("tool_choice") not in (None, "none"):
            raise ProviderConfigError("tool_choice requires tools")
        if "stop" in body:
            stop = body["stop"]
            request_body["stop_sequences"] = [stop] if isinstance(stop, str) else stop
        schema = self._schema(body.get("response_format"))
        if schema:
            request_body["output_config"] = {"format": schema}
        key = _api_key(profile, environ)
        if not key:
            raise ProviderConfigError("the Anthropic adapter requires an API-key environment variable")
        headers = {"Content-Type": "application/json", "x-api-key": key,
                   "anthropic-version": "2023-06-01"}
        payload = _request_json(profile.base_url.rstrip("/") + "/messages", "POST", request_body, headers)
        return self._normalize(profile, payload)

    def list_models(self, profile: Profile, environ: dict[str, str]) -> list[str]:
        key = _api_key(profile, environ)
        if not key:
            raise ProviderConfigError("the Anthropic adapter requires an API-key environment variable")
        payload = _request_json(profile.base_url.rstrip("/") + "/models?limit=1000", "GET", None,
                                {"x-api-key": key, "anthropic-version": "2023-06-01"})
        data = payload.get("data")
        if not isinstance(data, list):
            raise ProviderResponseError
        models = [item["id"] for item in data
                  if isinstance(item, dict) and isinstance(item.get("id"), str)]
        if len(models) != len(data):
            raise ProviderResponseError
        return models


class ProviderHTTPError(Exception):
    def __init__(self, status: int):
        self.status = status


class ProviderConnectionError(Exception):
    pass


class ProviderResponseError(Exception):
    pass


ADAPTERS: dict[str, ProviderAdapter] = {
    OpenAICompatible.name: OpenAICompatible(),
    Anthropic.name: Anthropic(),
}

PROVIDERS = {
    "openai": ("openai-compatible", "https://api.openai.com/v1", "OPENAI_API_KEY"),
    "openrouter": ("openai-compatible", "https://openrouter.ai/api/v1", "OPENROUTER_API_KEY"),
    "gemini": ("openai-compatible", "https://generativelanguage.googleapis.com/v1beta/openai", "GEMINI_API_KEY"),
    "anthropic": ("anthropic", "https://api.anthropic.com/v1", "ANTHROPIC_API_KEY"),
    "ollama": ("openai-compatible", "http://127.0.0.1:11434/v1", None),
    "lm-studio": ("openai-compatible", "http://127.0.0.1:1234/v1", None),
    "bedrock": ("openai-compatible", None, "AWS_BEARER_TOKEN_BEDROCK"),
    "custom": ("openai-compatible", None, None),
}


def register_adapter(adapter: ProviderAdapter) -> None:
    """Register a provider-specific adapter with the common chat-completions contract."""
    if not NAME_RE.fullmatch(adapter.name) or adapter.name in ADAPTERS:
        raise ValueError(f"invalid or duplicate provider adapter name: {adapter.name!r}")
    ADAPTERS[adapter.name] = adapter


def config_path(home: Path) -> Path:
    return home / CONFIG_NAME


def validate_url(value: str) -> str:
    try:
        parsed = urlsplit(value)
        hostname = parsed.hostname
    except ValueError:
        raise ProviderConfigError("endpoint must be a valid http(s) URL") from None
    if (parsed.scheme not in ("http", "https") or not hostname or parsed.username or parsed.password
            or parsed.query or parsed.fragment):
        raise ProviderConfigError("endpoint must be an http(s) URL without credentials, query, or fragment")
    if parsed.scheme == "http" and hostname not in ("127.0.0.1", "localhost", "::1"):
        raise ProviderConfigError("remote model endpoints must use HTTPS")
    if parsed.path.endswith("/chat/completions"):
        raise ProviderConfigError("endpoint must be the API base URL, not a chat-completions URL")
    return value.rstrip("/")


def validate_profile(name: str, raw: dict) -> Profile:
    if not NAME_RE.fullmatch(name):
        raise ProviderConfigError(f"invalid model profile name: {name!r}")
    if not isinstance(raw, dict) or set(raw) - {"adapter", "base_url", "model", "api_key_env", "context_tokens"}:
        raise ProviderConfigError(f"invalid fields in profile {name!r}")
    adapter = raw.get("adapter")
    if not isinstance(adapter, str) or adapter not in ADAPTERS:
        raise ProviderConfigError(f"profile {name!r} uses an unavailable adapter")
    base_url = raw.get("base_url")
    model = raw.get("model")
    api_key_env = raw.get("api_key_env")
    context_tokens = raw.get("context_tokens", 16384)
    if not isinstance(base_url, str):
        raise ProviderConfigError(f"profile {name!r} needs a base_url")
    base_url = validate_url(base_url)
    if not isinstance(model, str) or not model.strip() or len(model) > 256:
        raise ProviderConfigError(f"profile {name!r} needs a model identifier")
    if api_key_env is not None and (not isinstance(api_key_env, str) or not ENV_RE.fullmatch(api_key_env)):
        raise ProviderConfigError(f"profile {name!r} has an invalid api_key_env")
    if isinstance(context_tokens, bool) or not isinstance(context_tokens, int) or not 256 <= context_tokens <= 10_000_000:
        raise ProviderConfigError(f"profile {name!r} context_tokens must be between 256 and 10000000")
    return Profile(name, adapter, base_url, model.strip(), api_key_env, context_tokens)


def load_config(home: Path) -> dict:
    path = config_path(home)
    if not path.exists():
        return {"version": 1, "profiles": {}, "roles": {}}
    if path.is_symlink() or not path.is_file():
        raise ProviderConfigError(f"{path} must be a regular, non-symlink file")
    try:
        if path.stat().st_size > MAX_CONFIG_BYTES:
            raise ProviderConfigError("provider configuration is too large")
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as error:
        raise ProviderConfigError(f"cannot read provider configuration: {type(error).__name__}") from None
    if not isinstance(data, dict) or set(data) != {"version", "profiles", "roles"} or data.get("version") != 1:
        raise ProviderConfigError("unsupported provider configuration format")
    profiles, roles = data.get("profiles"), data.get("roles")
    if not isinstance(profiles, dict) or not isinstance(roles, dict) or set(roles) - set(ROLES):
        raise ProviderConfigError("invalid provider profiles or roles")
    for name, raw in profiles.items():
        validate_profile(name, raw)
    for role, name in roles.items():
        if not isinstance(name, str) or name not in profiles:
            raise ProviderConfigError(f"role {role!r} refers to an unknown model profile")
    return data


def save_config(home: Path, data: dict) -> None:
    for name, raw in data["profiles"].items():
        validate_profile(name, raw)
    if set(data["roles"]) - set(ROLES) or any(name not in data["profiles"] for name in data["roles"].values()):
        raise ProviderConfigError("invalid model role selection")
    home.mkdir(parents=True, exist_ok=True)
    path = config_path(home)
    if path.is_symlink():
        raise ProviderConfigError(f"refusing to replace symlink: {path}")
    fd, temporary = tempfile.mkstemp(prefix=".providers-", dir=home)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as stream:
            json.dump(data, stream, indent=2, sort_keys=True)
            stream.write("\n")
            stream.flush()
            os.fsync(stream.fileno())
        os.chmod(temporary, 0o600)
        os.replace(temporary, path)
    finally:
        Path(temporary).unlink(missing_ok=True)


def select_profile(config: dict, model: str) -> Profile:
    profiles, roles = config["profiles"], config["roles"]
    if model in profiles:
        name = model
    else:
        role = {"base": "assistant", "assistant": "assistant",
                "student": "writer", "writer": "writer",
                "reference": "reference"}.get(model, "assistant")
        name = roles.get(role) or roles.get("assistant")
    if not name or name not in profiles:
        raise ProviderConfigError("no model is configured; run `dawnr model connect`")
    return validate_profile(name, profiles[name])


def _reply(status: int, payload: dict) -> tuple[int, bytes]:
    return status, json.dumps(payload, separators=(",", ":")).encode("utf-8")


def make_handler(home: Path, environ: dict[str, str] | None = None):
    environ = os.environ if environ is None else environ

    class Handler(BaseHTTPRequestHandler):
        server_version = "dawnr-model-gateway/1"

        def log_message(self, _format, *_args):
            return

        def send_json(self, status: int, payload: dict):
            body = json.dumps(payload, separators=(",", ":")).encode("utf-8")
            self.send_response(status)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def do_GET(self):
            if self.path == "/health":
                self.send_json(200, {"ok": True, "service": "dawnr-model-gateway"})
                return
            if self.path == "/props":
                try:
                    profile = select_profile(load_config(home), "base")
                except ProviderConfigError as error:
                    self.send_json(503, {"error": {"message": str(error)}})
                    return
                self.send_json(200, {"default_generation_settings": {"n_ctx": profile.context_tokens}})
                return
            if self.path == "/v1/models":
                try:
                    config = load_config(home)
                    models = [{"id": name, "object": "model", "owned_by": "configured provider"}
                              for name in sorted(config["profiles"])]
                except ProviderConfigError as error:
                    self.send_json(503, {"error": {"message": str(error)}})
                    return
                self.send_json(200, {"object": "list", "data": models})
                return
            self.send_json(404, {"error": {"message": "not found"}})

        def do_POST(self):
            if self.path != "/v1/chat/completions":
                self.send_json(404, {"error": {"message": "not found"}})
                return
            try:
                length = int(self.headers.get("Content-Length", "0"))
            except ValueError:
                self.send_json(400, {"error": {"message": "invalid content length"}})
                return
            if length <= 0 or length > MAX_REQUEST_BYTES:
                self.send_json(413, {"error": {"message": "request body is empty or too large"}})
                return
            try:
                body = json.loads(self.rfile.read(length))
            except (UnicodeDecodeError, json.JSONDecodeError):
                self.send_json(400, {"error": {"message": "request body must be valid JSON"}})
                return
            if not isinstance(body, dict) or not isinstance(body.get("messages"), list):
                self.send_json(400, {"error": {"message": "request needs a messages array"}})
                return
            if body.get("stream"):
                self.send_json(400, {"error": {"message": "streaming is not supported by this gateway yet"}})
                return
            requested_model = body.get("model", "base")
            if not isinstance(requested_model, str):
                self.send_json(400, {"error": {"message": "model must be a string"}})
                return
            try:
                config = load_config(home)
                profile = select_profile(config, requested_model)
                response = ADAPTERS[profile.adapter].complete(profile, body, environ)
            except ProviderConfigError as error:
                self.send_json(503, {"error": {"message": str(error)}})
                return
            except ProviderHTTPError as error:
                self.send_json(error.status, {"error": {"message": f"configured provider returned HTTP {error.status}"}})
                return
            except ProviderConnectionError:
                self.send_json(502, {"error": {"message": "could not connect to configured provider"}})
                return
            except ProviderResponseError:
                self.send_json(502, {"error": {"message": "configured provider returned an invalid chat response"}})
                return
            self.send_json(200, response)

    return Handler


def serve(home: Path, host: str = "127.0.0.1", port: int = 8712) -> None:
    if host not in ("127.0.0.1", "localhost", "::1"):
        raise ValueError("the model gateway must listen on loopback")
    load_config(home)
    server = ThreadingHTTPServer((host, port), make_handler(home))
    server.daemon_threads = True
    try:
        server.serve_forever()
    finally:
        server.server_close()


def profile_summary(name: str, raw: dict) -> str:
    parsed = urlsplit(raw["base_url"])
    endpoint = f"{parsed.scheme}://{parsed.netloc}{parsed.path}"
    return f"{name}: {raw['adapter']} {raw['model']} at {endpoint}"


def _connect_profile(provider: str, name: str, model: str, url: str | None,
                     region: str | None, api_key_env: str | None, context_tokens: int,
                     config: dict) -> None:
    if provider not in PROVIDERS:
        raise ProviderConfigError(f"unknown provider preset {provider!r}")
    adapter, preset_url, preset_key_env = PROVIDERS[provider]
    if provider == "bedrock":
        if not region or not re.fullmatch(r"[a-z]{2}(?:-gov)?-[a-z]+-\d", region):
            raise ProviderConfigError("Bedrock requires a region such as us-east-1")
        preset_url = f"https://bedrock-runtime.{region}.amazonaws.com/openai/v1"
    base_url = url or preset_url
    if not base_url:
        raise ProviderConfigError("custom providers require --url")
    key_env = api_key_env if api_key_env is not None else preset_key_env
    raw = {"adapter": adapter, "base_url": base_url, "model": model,
           "api_key_env": key_env, "context_tokens": context_tokens}
    validate_profile(name, raw)
    config["profiles"][name] = raw
    for role in ROLES:
        config["roles"][role] = name


def cli(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Configure and inspect Dawnr model providers.")
    sub = parser.add_subparsers(dest="command", required=True)
    connect = sub.add_parser("connect", help="guided setup for a local or hosted model")
    connect.add_argument("--provider", choices=sorted(PROVIDERS))
    connect.add_argument("--name", help="profile name")
    connect.add_argument("--model", help="provider's model identifier")
    connect.add_argument("--url", help="API base URL, required for custom providers")
    connect.add_argument("--region", help="AWS region for Bedrock")
    connect.add_argument("--api-key-env", help="environment variable holding the API key")
    connect.add_argument("--context-tokens", type=int, default=16384)
    add = sub.add_parser("add", help="add a model endpoint")
    add.add_argument("name")
    add.add_argument("--adapter", choices=sorted(ADAPTERS), default="openai-compatible")
    add.add_argument("--url", required=True, help="provider API base URL; local HTTP is allowed on loopback")
    add.add_argument("--model", required=True, help="model identifier accepted by the provider")
    add.add_argument("--api-key-env", help="environment variable holding the API key; the key is never saved")
    add.add_argument("--context-tokens", type=int, default=16384, help="model context size used for prompt fitting")
    listing = sub.add_parser("list", help="list configured model endpoints")
    models = sub.add_parser("models", help="list model identifiers offered by a provider")
    models.add_argument("name")
    use = sub.add_parser("use", help="select a configured model for Dawnr inference")
    use.add_argument("name")
    use.add_argument("--role", choices=(*ROLES, "all"), default="all")
    remove = sub.add_parser("remove", help="remove a model endpoint")
    remove.add_argument("name")
    adapters = sub.add_parser("adapters", help="list provider adapters installed in Dawnr")
    test = sub.add_parser("test", help="send a small request to verify an endpoint")
    test.add_argument("name")
    test.add_argument("--quick", action="store_true", help="test chat only; skip tool and JSON Schema probes")
    sub.add_parser("validate", help="check that a provider is selected")
    remote = sub.add_parser("is-remote", help="report whether a selected role sends prompts off this machine")
    remote.add_argument("--role", choices=ROLES, default="assistant")
    args = parser.parse_args(argv)
    home = Path(os.environ.get("DAWNR_HOME") or Path.home() / ".local/share/dawnr")
    try:
        config = load_config(home)
        if args.command == "connect":
            provider = args.provider
            if provider is None:
                options = ", ".join(sorted(PROVIDERS))
                if not sys.stdin.isatty():
                    raise ProviderConfigError(f"choose a provider with --provider ({options})")
                provider = input(f"Provider ({options}): ").strip().lower()
            name = args.name or (input("Profile name: ").strip() if sys.stdin.isatty() else "")
            model = args.model or (input("Model identifier: ").strip() if sys.stdin.isatty() else "")
            region = args.region
            if provider == "bedrock" and not region and sys.stdin.isatty():
                region = input("AWS region (for example us-east-1): ").strip()
            url = args.url
            if provider == "custom" and not url and sys.stdin.isatty():
                url = input("Provider API base URL: ").strip()
            key_env = args.api_key_env
            if provider == "custom" and key_env is None and sys.stdin.isatty():
                key_env = input("API-key environment variable (leave blank for none): ").strip() or None
            if not name or not model:
                raise ProviderConfigError("connect needs --name and --model (or an interactive terminal)")
            _connect_profile(provider, name, model, url, region, key_env,
                             args.context_tokens, config)
            save_config(home, config)
            print(f"connected {provider} as {name}; it is selected for assistant, writer, and reference")
            key_env = config["profiles"][name]["api_key_env"]
            if key_env:
                print(f"set {key_env} using your shell or secret manager; Dawnr never stores the key")
            print(f"run `dawnr model test {name}` to verify chat, tool calling, and JSON Schema support")
        elif args.command == "add":
            validate_profile(args.name, {"adapter": args.adapter, "base_url": args.url, "model": args.model,
                                         "api_key_env": args.api_key_env, "context_tokens": args.context_tokens})
            config["profiles"][args.name] = {"adapter": args.adapter, "base_url": validate_url(args.url),
                                             "model": args.model, "api_key_env": args.api_key_env,
                                             "context_tokens": args.context_tokens}
            save_config(home, config)
            print(f"added {args.name}; select it with `dawnr model use {args.name}`")
            if args.api_key_env:
                print(f"set {args.api_key_env} in your shell before running Dawnr")
        elif args.command == "list":
            if not config["profiles"]:
                print("no model endpoints configured; run `dawnr model connect`")
            for name, raw in sorted(config["profiles"].items()):
                print(profile_summary(name, raw))
            for role, name in sorted(config["roles"].items()):
                print(f"  {role}: {name}")
        elif args.command == "models":
            if args.name not in config["profiles"]:
                raise ProviderConfigError(f"unknown model profile {args.name!r}")
            profile = validate_profile(args.name, config["profiles"][args.name])
            if (profile.adapter == OpenAICompatible.name
                    and (urlsplit(profile.base_url).hostname or "").startswith("bedrock-runtime.")):
                raise ProviderConfigError(
                    "the Bedrock Runtime Chat Completions endpoint does not list models; use a model ID from Bedrock")
            list_models = getattr(ADAPTERS[profile.adapter], "list_models", None)
            if list_models is None:
                raise ProviderConfigError(f"adapter {profile.adapter!r} cannot list models")
            found = list_models(profile, dict(os.environ))
            if not found:
                print(f"{args.name}: provider returned no models")
            else:
                for model in found:
                    print(model)
        elif args.command == "use":
            if args.name not in config["profiles"]:
                raise ProviderConfigError(f"unknown model profile {args.name!r}")
            selected = ROLES if args.role == "all" else (args.role,)
            for role in selected:
                config["roles"][role] = args.name
            save_config(home, config)
            print(f"selected {args.name} for {', '.join(selected)}")
        elif args.command == "remove":
            if args.name not in config["profiles"]:
                raise ProviderConfigError(f"unknown model profile {args.name!r}")
            del config["profiles"][args.name]
            config["roles"] = {role: name for role, name in config["roles"].items() if name != args.name}
            save_config(home, config)
            print(f"removed {args.name}; model files and provider accounts are not changed")
        elif args.command == "adapters":
            for name in sorted(ADAPTERS):
                print(name)
        elif args.command == "test":
            if args.name not in config["profiles"]:
                raise ProviderConfigError(f"unknown model profile {args.name!r}")
            profile = validate_profile(args.name, config["profiles"][args.name])
            adapter = ADAPTERS[profile.adapter]
            env = dict(os.environ)
            response = adapter.complete(profile, {
                "messages": [{"role": "user", "content": "Reply with exactly: Dawnr provider test"}],
                "temperature": 0, "max_tokens": 16,
            }, env)
            print(f"chat: supported ({args.name} responded)")
            if not args.quick:
                tool_response = _capability_probe(adapter, profile, env, {
                    "messages": [{"role": "user", "content": "Call the dawnr_ping function now."}],
                    "tools": [{"type": "function", "function": {
                        "name": "dawnr_ping", "description": "A test function.",
                        "parameters": {"type": "object", "properties": {}, "required": [],
                                       "additionalProperties": False}}}],
                    "tool_choice": {"type": "function", "function": {"name": "dawnr_ping"}},
                    "temperature": 0, "max_tokens": 64,
                })
                tool_message = _first_message(tool_response)
                tool_calls = tool_message.get("tool_calls", []) if tool_message else []
                tool_supported = False
                if isinstance(tool_calls, list):
                    for call in tool_calls:
                        function = call.get("function") if isinstance(call, dict) else None
                        try:
                            arguments = json.loads(function.get("arguments", "")) if isinstance(function, dict) else None
                        except (TypeError, json.JSONDecodeError):
                            arguments = None
                        if (isinstance(call, dict) and isinstance(call.get("id"), str) and call["id"]
                                and isinstance(function, dict) and function.get("name") == "dawnr_ping"
                                and isinstance(arguments, dict)):
                            tool_supported = True
                            break
                print(f"tool calling: {'supported' if tool_supported else 'not confirmed'}")
                schema_response = _capability_probe(adapter, profile, env, {
                    "messages": [{"role": "user", "content": "Return an object with ok set to false."}],
                    "response_format": {"type": "json_schema", "json_schema": {
                        "name": "dawnr_capability_probe",
                        "schema": {"type": "object", "properties": {"ok": {"type": "boolean", "enum": [True]}},
                                   "required": ["ok"], "additionalProperties": False},
                        "strict": True}},
                    "temperature": 0, "max_tokens": 64,
                })
                structured_message = _first_message(schema_response)
                try:
                    structured_value = json.loads(structured_message.get("content", "")) if structured_message else None
                except (TypeError, json.JSONDecodeError):
                    structured_value = None
                supported = isinstance(structured_value, dict) and structured_value.get("ok") is True
                print(f"JSON Schema output: {'supported' if supported else 'not confirmed'}")
                if not tool_supported or not supported:
                    return 1
        elif args.command == "validate":
            selected = sorted(set(config["roles"].values()))
            if not selected:
                raise ProviderConfigError("no model is configured; run `dawnr model connect`")
            print(f"ready: {', '.join(selected)}")
        elif args.command == "is-remote":
            selected = config["roles"].get(args.role) or config["roles"].get("assistant")
            if not selected:
                raise ProviderConfigError("no model is configured")
            parsed = urlsplit(config["profiles"][selected]["base_url"])
            return 0 if parsed.hostname not in ("127.0.0.1", "localhost", "::1") else 1
        return 0
    except ProviderConfigError as error:
        parser.exit(2, f"dawnr model: {error}\n")
    except (ProviderConnectionError, ProviderResponseError):
        parser.exit(1, "dawnr model: provider connection or response failed; check the endpoint and adapter\n")
    except ProviderHTTPError as error:
        parser.exit(1, f"dawnr model: provider returned HTTP {error.status}\n")
    return 2


def _first_message(response: dict) -> dict | None:
    choices = response.get("choices")
    if not isinstance(choices, list) or not choices or not isinstance(choices[0], dict):
        return None
    message = choices[0].get("message")
    return message if isinstance(message, dict) else None


def _capability_probe(adapter: ProviderAdapter, profile: Profile, environ: dict[str, str], body: dict) -> dict:
    try:
        return adapter.complete(profile, body, environ)
    except ProviderHTTPError as error:
        if error.status in (400, 404, 415, 422):
            return {}
        raise


def main(argv: list[str] | None = None) -> int:
    argv = list(sys.argv[1:] if argv is None else argv)
    if argv and argv[0] == "serve":
        parser = argparse.ArgumentParser(description="Run the local Dawnr model gateway.")
        parser.add_argument("command", choices=["serve"])
        parser.add_argument("--home", type=Path, default=Path(os.environ.get("DAWNR_HOME") or Path.home() / ".local/share/dawnr"))
        parser.add_argument("--host", default="127.0.0.1")
        parser.add_argument("--port", type=int, default=8712)
        args = parser.parse_args(argv)
        serve(args.home, args.host, args.port)
        return 0
    return cli(argv)


if __name__ == "__main__":
    raise SystemExit(main())
