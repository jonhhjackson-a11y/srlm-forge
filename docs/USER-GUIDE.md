# Using Dawnr

Use Dawnr from your terminal to understand a repository, work on code, or
generate functions with tests and proof checks. Dawnr does not bundle a model;
connect a local or hosted provider with the guided setup.

## Install

You need Git, Python 3.10 or newer, and Linux, macOS, or Windows through WSL2.
The installer adds Dawnr's tools but does not download model weights or an
inference runtime.

```bash
git clone https://github.com/trestoncuzzort/dawnr
cd dawnr
./install.sh
export PATH="$HOME/.local/bin:$PATH"
dawnr doctor
```

The installer prints the exact command path, so you can use it immediately
even when `dawnr` is not on your `PATH`. Add the export line to your shell's
startup file if you want it available in future terminals.

On Ubuntu or Debian, install any prerequisites the installer reports, then
rerun it. A typical command is:

```bash
sudo apt install libgomp1 unzip bubblewrap
```

Start the guided setup:

```bash
dawnr model connect
```

Choose a provider preset, give the profile a name, and enter the model ID
accepted by that provider. Presets cover OpenAI, OpenRouter, Gemini, Amazon
Bedrock API keys, Anthropic, Ollama, and LM Studio. For a custom service, choose
`custom` and provide an OpenAI-compatible base URL. A local Ollama endpoint is
typically `http://127.0.0.1:11434/v1`; local HTTP is allowed only on loopback.

Non-interactive example for Bedrock:

```bash
dawnr model connect --provider bedrock --name work --region us-east-1 \
  --model YOUR_BEDROCK_MODEL_ID
# Set AWS_BEARER_TOKEN_BEDROCK through your shell or secret manager.
dawnr model test work
```

For providers that support model discovery, run `dawnr model models NAME`.
Bedrock's recommended `bedrock-runtime` Chat Completions endpoint does not
implement model listing, so enter its model ID directly. Remote endpoints must
use HTTPS.

Provider protocols and authentication are documented by the
[Bedrock API keys](https://docs.aws.amazon.com/bedrock/latest/userguide/api-keys-use.html),
[Bedrock Chat Completions API](https://docs.aws.amazon.com/bedrock/latest/userguide/inference-chat-completions.html),
[Bedrock structured outputs](https://docs.aws.amazon.com/bedrock/latest/userguide/structured-output.html),
[Gemini OpenAI compatibility](https://aistudio.google.com/docs/openai),
[Ollama OpenAI compatibility](https://docs.ollama.com/api/openai-compatibility), and
[Anthropic structured outputs](https://platform.claude.com/docs/en/build-with-claude/structured-outputs).

The wizard selects the new profile for assistant, writer, and reference. Keys
are read from the named environment variable at request time and are never
stored in Dawnr's configuration. Use `dawnr model use NAME --role ROLE` to
assign a different profile to one role. Profiles are stored in
`~/.local/share/dawnr/providers.json`; use `./install.sh --home "/path"` to
choose another Dawnr data directory.

The gateway keeps Dawnr callers on a local OpenAI-compatible chat-completions
interface. The OpenAI-compatible adapter supports providers with compatible
chat, tool-call, and JSON Schema behavior; the native Anthropic adapter maps
text, tools, and JSON Schema output to the Messages API. Streaming, image
messages, and unsupported provider-specific controls are rejected rather than
silently dropped. Run `dawnr model test NAME` to probe chat, tool calling, and
JSON Schema output. This sends three small requests and may incur provider
charges; `--quick` tests chat only. Support varies by model and endpoint. A
capability is reported as supported only when its probe returns the expected
shape.

The local model server must be running separately; Dawnr does not install or
manage it. Read all installer options with `./install.sh --help`.

The installer includes Dafny where supported. Additional provers are available
through the [proof-engine setup guide](../t/README.md).

## Try a repository task

Open a terminal in the project you want to work on after configuring a provider:

```bash
cd /path/to/your/project
dawnr do "Explain this project's structure and where its tests live" --read-only
```

The Dawnr gateway starts automatically when needed. A configured local model
service must already be running; hosted models are called through their provider
API. `dawnr model test NAME` checks chat and required task capabilities.

Run `dawnr` for an interactive session, or use `dawnr do "TASK"` for one task
that returns to your shell. For example:

```bash
dawnr do "Add a test for empty input in the parser"
```

Proposed changes appear for review before they are applied. In an interactive
session, `/undo` restores the last recorded change. `--read-only` allows file
reading and explanations while preventing edits and command execution.

### Longer tasks

A task may take up to 18 rounds and 40 steps. A step is one action, such as
reading part of a file, searching or running a command. A round is one turn
of the assistant, with the steps it asks for or its answer; the last round is
kept for the answer. If a task that reads many files, such as a review, stops
because it ran out of rounds or steps, give it more with `DAWNR_MAX_ROUNDS`
and `DAWNR_MAX_STEPS`:

```bash
DAWNR_MAX_ROUNDS=30 DAWNR_MAX_STEPS=60 dawnr do "Review the tests" --read-only
```

Each must be a whole number above 0. Any other value stops `dawnr` with a
message that names the setting, before a model is loaded and before the task
starts. Unset or empty, the defaults apply.

## Generate a checked function

Give the function's intended behavior and concrete examples:

```bash
dawnr ask "Write a function that returns the larger of two integers." \
  --test "assert larger(3, 5) == 5" \
  --test "assert larger(-2, -1) == -1" \
  --save-python larger.py --certificate larger.cert.json
dawnr check larger.cert.json
```

`ask` checks candidate code against the examples, examines its specification,
and runs available provers. It may take several minutes and may return a
reason it could not establish an answer. `check` replays the saved evidence
without generating another answer. Results name the checks that actually ran.

A proof covers the program's stated specification and assumptions. Read those
alongside the examples to decide whether they describe the behavior you need.

For existing code, start with `dawnr help verify`. For a specification you
already wrote, use `dawnr help prove`.

## Get help and recover

`dawnr --help` and `dawnr help COMMAND` work without starting the gateway. From a
fresh source checkout, `./bin/dawnr --help` works before installation too.

| What happened | Next step |
|---|---|
| `dawnr: command not found` | Run the full command path printed by the installer, or add `~/.local/bin` to `PATH`. |
| No model is configured | Run `dawnr model connect` for guided setup, or use `dawnr model add NAME --url URL --model ID` for a custom profile. |
| Provider authentication or connection fails | Check the endpoint, the API-key environment variable, and the provider's logs or status page; use `dawnr model test NAME`. |
| A local model does not answer | Start the local model server separately and confirm its OpenAI-compatible `/v1/chat/completions` endpoint is reachable. |
| The sandbox cannot run | Follow the diagnostic from `dawnr doctor`. Commands that need sandboxing stop until it works. |
| You want to stop Dawnr's gateway | Run `dawnr serve stop`. The next task starts it again. |

## More workflows

- `dawnr cite "QUESTION" FILE` answers with quotations from a document.
- `dawnr calc "QUESTION WITH NUMBERS"` checks a numerical answer against separately evaluated workings.
- `dawnr ui` opens the local browser interface.
- `dawnr mcp` exposes the checks to an MCP client.

The assistant's web tools are off unless `--online` is set. A hosted model
provider still receives model requests whenever one is selected.
See [privacy](../PRIVACY.md), the [command reference](COMMANDS.md), and the
[assistant's tool boundaries](../DAWNR-AGENT.md) for details.

Training scripts and older research interfaces are documented in the
[historical harness guide](HISTORICAL-HARNESS-GUIDE.md). They are not needed
to install or use the current terminal application.
