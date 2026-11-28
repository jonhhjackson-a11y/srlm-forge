import json
from pathlib import Path
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.error import HTTPError
from urllib.request import Request, urlopen

import pytest

from locallm import model_gateway as gateway


class Upstream(BaseHTTPRequestHandler):
    seen = []
    answer = {"choices": [{"message": {"content": "ok"}}]}
    status = 200

    def log_message(self, *_args):
        pass

    def do_POST(self):
        payload = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
        auth = self.headers.get("Authorization") or self.headers.get("x-api-key")
        self.__class__.seen.append((self.path, auth, payload))
        body = json.dumps(self.__class__.answer).encode()
        self.send_response(self.__class__.status)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        auth = self.headers.get("Authorization") or self.headers.get("x-api-key")
        self.__class__.seen.append((self.path, auth, None))
        body = json.dumps({"data": [{"id": "model-a"}, {"id": "model-b"}]}).encode()
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)


@pytest.fixture
def upstream():
    Upstream.seen = []
    Upstream.status = 200
    Upstream.answer = {"choices": [{"message": {"content": "ok"}}]}
    server = ThreadingHTTPServer(("127.0.0.1", 0), Upstream)
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    try:
        yield f"http://127.0.0.1:{server.server_port}/v1"
    finally:
        server.shutdown()
        thread.join(timeout=3)
        server.server_close()


def profile(url="https://models.example/v1", model="remote-model", key_env=None, context=32768):
    return {"adapter": "openai-compatible", "base_url": url, "model": model,
            "api_key_env": key_env, "context_tokens": context}


def test_endpoint_validation_allows_loopback_http_and_requires_https_remotely():
    assert gateway.validate_url("http://localhost:11434/v1/") == "http://localhost:11434/v1"
    assert gateway.validate_url("https://models.example/v1") == "https://models.example/v1"
    for url in ("http://models.example/v1", "https://user:pass@models.example/v1",
                "https://models.example/v1?token=secret", "ftp://models.example/v1", "https://[::1"):
        with pytest.raises(gateway.ProviderConfigError):
            gateway.validate_url(url)


def test_provider_config_keeps_keys_out_and_has_private_permissions(tmp_path):
    config = {"version": 1, "profiles": {"main": profile(key_env="MY_MODEL_KEY")}, "roles": {"assistant": "main"}}
    gateway.save_config(tmp_path, config)
    path = gateway.config_path(tmp_path)
    assert path.stat().st_mode & 0o777 == 0o600
    assert "MY_MODEL_KEY" in path.read_text()
    assert "secret-value" not in path.read_text()
    assert gateway.load_config(tmp_path) == config


def test_openai_compatible_adapter_rewrites_model_and_reads_api_key_from_environment(upstream):
    selected = gateway.validate_profile(
        "main", profile(url=upstream, model="provider-id", key_env="MODEL_KEY"))
    result = gateway.ADAPTERS[selected.adapter].complete(
        selected, {"model": "base", "messages": [{"role": "user", "content": "hello"}], "cache_prompt": True},
        {"MODEL_KEY": "secret-value"})
    assert result["choices"][0]["message"]["content"] == "ok"
    assert Upstream.seen[-1] == ("/v1/chat/completions", "Bearer secret-value",
                                 {"model": "provider-id", "messages": [{"role": "user", "content": "hello"}]})


def test_openai_adapter_refuses_llama_specific_extensions_before_sending(upstream):
    selected = gateway.validate_profile("main", profile(url=upstream))
    with pytest.raises(gateway.ProviderConfigError, match="does not translate llama.cpp"):
        gateway.ADAPTERS[selected.adapter].complete(
            selected, {"messages": [{"role": "user", "content": "hello"}], "grammar": 'root ::= "ok"'}, {})
    assert not Upstream.seen


def test_openai_adapter_rejects_success_responses_without_a_chat_message(upstream):
    Upstream.answer = {"choices": []}
    selected = gateway.validate_profile("main", profile(url=upstream))
    with pytest.raises(gateway.ProviderResponseError):
        gateway.ADAPTERS[selected.adapter].complete(
            selected, {"messages": [{"role": "user", "content": "hello"}]}, {})


def test_gemini_openai_compatible_endpoint_keeps_its_custom_path():
    assert gateway.OpenAICompatible.endpoint("https://generativelanguage.googleapis.com/v1beta/openai") == (
        "https://generativelanguage.googleapis.com/v1beta/openai/chat/completions")
    assert gateway.OpenAICompatible.models_endpoint("https://generativelanguage.googleapis.com/v1beta/openai") == (
        "https://generativelanguage.googleapis.com/v1beta/openai/models")


def test_anthropic_adapter_translates_tools_schema_and_response(upstream):
    Upstream.answer = {
        "id": "msg_1", "content": [{"type": "tool_use", "id": "call_2",
                                       "name": "lookup", "input": {"query": "next"}}],
        "stop_reason": "tool_use", "usage": {"input_tokens": 12, "output_tokens": 4},
    }
    selected = gateway.validate_profile(
        "main", {"adapter": "anthropic", "base_url": upstream, "model": "claude-test",
                 "api_key_env": "ANTHROPIC_KEY", "context_tokens": 4096})
    result = gateway.ADAPTERS["anthropic"].complete(selected, {
        "messages": [
            {"role": "system", "content": "Be concise"},
            {"role": "user", "content": "Find a result"},
            {"role": "assistant", "content": None, "tool_calls": [
                {"id": "call_1", "type": "function",
                 "function": {"name": "lookup", "arguments": '{"query":"first"}'}}]},
            {"role": "tool", "tool_call_id": "call_1", "content": '{"result":"one"}'},
        ],
        "tools": [{"type": "function", "function": {
            "name": "lookup", "description": "Find something",
            "parameters": {"type": "object", "properties": {"query": {"type": "string"}}}}}],
        "tool_choice": {"type": "function", "function": {"name": "lookup"}},
        "response_format": {"type": "json_schema", "json_schema": {
            "name": "result", "schema": {"type": "object", "properties": {"ok": {"type": "boolean"}}}}},
        "max_tokens": 80,
    }, {"ANTHROPIC_KEY": "anthropic-secret"})
    assert result["choices"][0]["finish_reason"] == "tool_calls"
    assert result["choices"][0]["message"]["tool_calls"][0]["function"] == {
        "name": "lookup", "arguments": '{"query":"next"}'}
    assert result["usage"] == {"prompt_tokens": 12, "completion_tokens": 4, "total_tokens": 16}
    path, auth, sent = Upstream.seen[-1]
    assert (path, auth) == ("/v1/messages", "anthropic-secret")
    assert sent["system"] == "Be concise"
    assert sent["messages"][1]["content"] == [{
        "type": "tool_use", "id": "call_1", "name": "lookup", "input": {"query": "first"}}]
    assert sent["messages"][2]["content"][0]["type"] == "tool_result"
    assert sent["tools"][0]["input_schema"]["type"] == "object"
    assert sent["tool_choice"] == {"type": "tool", "name": "lookup"}
    assert sent["output_config"]["format"]["schema"]["type"] == "object"


def test_anthropic_adapter_refuses_untranslatable_fields(upstream):
    selected = gateway.validate_profile(
        "main", {"adapter": "anthropic", "base_url": upstream, "model": "claude-test",
                 "api_key_env": "ANTHROPIC_KEY", "context_tokens": 4096})
    with pytest.raises(gateway.ProviderConfigError, match="cannot translate request fields"):
        gateway.ADAPTERS["anthropic"].complete(
            selected, {"messages": [{"role": "user", "content": "hello"}], "seed": 1},
            {"ANTHROPIC_KEY": "secret"})
    with pytest.raises(gateway.ProviderConfigError, match="JSON Schema"):
        gateway.ADAPTERS["anthropic"].complete(
            selected, {"messages": [{"role": "user", "content": "hello"}],
                       "response_format": {"type": "json_object"}}, {"ANTHROPIC_KEY": "secret"})
    assert not Upstream.seen


def test_provider_connect_presets_select_profile_and_never_store_keys(tmp_path, monkeypatch, capsys):
    monkeypatch.setenv("DAWNR_HOME", str(tmp_path))
    monkeypatch.setenv("AWS_BEARER_TOKEN_BEDROCK", "bedrock-secret")
    assert gateway.cli(["connect", "--provider", "bedrock", "--name", "aws",
                        "--model", "openai.gpt-oss-120b-1:0", "--region", "us-west-2"]) == 0
    output = capsys.readouterr().out
    assert "set AWS_BEARER_TOKEN_BEDROCK" in output
    config = gateway.load_config(tmp_path)
    assert config["profiles"]["aws"]["base_url"] == (
        "https://bedrock-runtime.us-west-2.amazonaws.com/openai/v1")
    assert config["roles"] == {"assistant": "aws", "writer": "aws", "reference": "aws"}
    assert "bedrock-secret" not in gateway.config_path(tmp_path).read_text()


def test_interactive_custom_connect_prompts_for_api_key_environment_variable(
        tmp_path, monkeypatch, capsys):
    class Terminal:
        @staticmethod
        def isatty():
            return True

    answers = iter(("custom", "demo", "model-a", "https://models.example/v1", "MODEL_KEY"))
    monkeypatch.setattr(gateway.sys, "stdin", Terminal())
    monkeypatch.setattr("builtins.input", lambda _prompt: next(answers))
    monkeypatch.setenv("DAWNR_HOME", str(tmp_path))
    assert gateway.cli(["connect"]) == 0
    profile_data = gateway.load_config(tmp_path)["profiles"]["demo"]
    assert profile_data["api_key_env"] == "MODEL_KEY"
    assert profile_data["adapter"] == "openai-compatible"
    assert "set MODEL_KEY" in capsys.readouterr().out


def test_models_command_lists_openai_compatible_models(upstream, tmp_path, monkeypatch, capsys):
    monkeypatch.setenv("DAWNR_HOME", str(tmp_path))
    gateway.save_config(tmp_path, {"version": 1, "profiles": {
        "hosted": profile(url=upstream, key_env="MODEL_KEY")}, "roles": {}})
    monkeypatch.setenv("MODEL_KEY", "secret")
    assert gateway.cli(["models", "hosted"]) == 0
    assert capsys.readouterr().out.splitlines() == ["model-a", "model-b"]
    assert Upstream.seen[-1] == ("/v1/models", "Bearer secret", None)


def test_model_test_reports_chat_and_capabilities(tmp_path, monkeypatch, capsys):
    class CapabilityAdapter:
        name = "test-capabilities"

        @staticmethod
        def complete(_profile, body, _environ):
            if "tools" in body:
                return {"choices": [{"message": {"role": "assistant", "tool_calls": [
                    {"id": "test-call", "function": {"name": "dawnr_ping", "arguments": "{}"}}]}}]}
            if "response_format" in body:
                return {"choices": [{"message": {"content": '{"ok":true}'}}]}
            return {"choices": [{"message": {"content": "ok"}}]}

    monkeypatch.setitem(gateway.ADAPTERS, CapabilityAdapter.name, CapabilityAdapter())
    monkeypatch.setenv("DAWNR_HOME", str(tmp_path))
    gateway.save_config(tmp_path, {"version": 1, "profiles": {
        "test": {"adapter": CapabilityAdapter.name, "base_url": "https://models.example/v1",
                 "model": "test", "api_key_env": None, "context_tokens": 4096}}, "roles": {}})
    assert gateway.cli(["test", "test"]) == 0
    assert capsys.readouterr().out.splitlines() == [
        "chat: supported (test responded)", "tool calling: supported", "JSON Schema output: supported"]


def test_model_test_fails_when_required_capabilities_are_not_confirmed(tmp_path, monkeypatch, capsys):
    class LimitedAdapter:
        name = "test-limited"

        @staticmethod
        def complete(_profile, body, _environ):
            if "response_format" in body:
                return {"choices": [{"message": {"content": '{"ok":false}'}}]}
            return {"choices": [{"message": {"content": "ok"}}]}

    monkeypatch.setitem(gateway.ADAPTERS, LimitedAdapter.name, LimitedAdapter())
    monkeypatch.setenv("DAWNR_HOME", str(tmp_path))
    gateway.save_config(tmp_path, {"version": 1, "profiles": {
        "limited": {"adapter": LimitedAdapter.name, "base_url": "https://models.example/v1",
                    "model": "limited", "api_key_env": None, "context_tokens": 4096}}, "roles": {}})
    assert gateway.cli(["test", "limited"]) == 1
    assert capsys.readouterr().out.splitlines() == [
        "chat: supported (limited responded)", "tool calling: not confirmed",
        "JSON Schema output: not confirmed"]


def test_gateway_routes_model_alias_and_reports_configured_context(tmp_path, upstream):
    gateway.save_config(tmp_path, {
        "version": 1,
        "profiles": {"assistant": profile(url=upstream, model="assistant-model"),
                     "writer": profile(url=upstream, model="writer-model")},
        "roles": {"assistant": "assistant", "writer": "writer", "reference": "assistant"},
    })
    server = ThreadingHTTPServer(("127.0.0.1", 0), gateway.make_handler(tmp_path, {}))
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    try:
        base = f"http://127.0.0.1:{server.server_port}"
        with urlopen(base + "/props") as response:
            assert json.loads(response.read())["default_generation_settings"]["n_ctx"] == 32768
        request = Request(base + "/v1/chat/completions",
                          data=json.dumps({"model": "student", "messages": [{"role": "user", "content": "hello"}]}).encode(),
                          headers={"Content-Type": "application/json"})
        with urlopen(request) as response:
            assert json.loads(response.read())["choices"][0]["message"]["content"] == "ok"
        assert Upstream.seen[-1][2]["model"] == "writer-model"
    finally:
        server.shutdown()
        thread.join(timeout=3)
        server.server_close()


def test_gateway_refuses_unconfigured_model_without_exposing_provider_details(tmp_path):
    server = ThreadingHTTPServer(("127.0.0.1", 0), gateway.make_handler(tmp_path, {}))
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    try:
        request = Request(f"http://127.0.0.1:{server.server_port}/v1/chat/completions",
                          data=b'{"model":"base","messages":[{"role":"user","content":"private"}]}',
                          headers={"Content-Type": "application/json"})
        with pytest.raises(HTTPError) as caught:
            urlopen(request)
        assert getattr(caught.value, "code", None) == 503
        response_body = caught.value.read().decode()
        assert "no model is configured" in response_body
        assert "private" not in response_body
    finally:
        server.shutdown()
        thread.join(timeout=3)
        server.server_close()


def test_remove_profile_does_not_remove_files_or_provider_account(tmp_path, monkeypatch, capsys):
    monkeypatch.setenv("DAWNR_HOME", str(tmp_path))
    model_file = tmp_path / "weights.gguf"
    model_file.write_text("user model")
    gateway.save_config(tmp_path, {"version": 1, "profiles": {"local": profile(url="http://127.0.0.1:8000/v1")},
                                   "roles": {"assistant": "local"}})
    assert gateway.cli(["remove", "local"]) == 0
    assert model_file.read_text() == "user model"
    assert "not changed" in capsys.readouterr().out
    assert gateway.load_config(tmp_path)["profiles"] == {}


def test_cli_add_and_use_selects_one_inference_role(tmp_path, monkeypatch, capsys):
    monkeypatch.setenv("DAWNR_HOME", str(tmp_path))
    assert gateway.cli(["add", "hosted", "--url", "https://models.example/v1",
                        "--model", "provider-model", "--api-key-env", "MODEL_KEY"]) == 0
    assert "set MODEL_KEY" in capsys.readouterr().out
    assert gateway.cli(["use", "hosted", "--role", "writer"]) == 0
    assert gateway.cli(["validate"]) == 0
    config = gateway.load_config(tmp_path)
    assert config["roles"] == {"writer": "hosted"}
    assert "MODEL_KEY" in gateway.config_path(tmp_path).read_text()
    assert "secret-value" not in gateway.config_path(tmp_path).read_text()
