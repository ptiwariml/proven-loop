# proven-loop

`proven-loop` is a general-purpose LLM agent loop written in Lean 4. It derives from [aws-samples/sample-minimal-lean-agent](https://github.com/aws-samples/sample-minimal-lean-agent) (commit `642ebb3`), which is a Lean 4 port of the [pi](https://github.com/badlogic/pi-mono) coding agent.

Every tool call passes through a pure pre-execution gate (`LeanAgent.decide`), every turn runs through a pure stop-bookkeeping transition (`LeanAgent.stopStep`), and every proposal, decision, execution, and stop event can be logged to a redacted JSONL trace. Machine-checked Lean 4 theorems cover the same pure functions that the runtime loop calls.

## Quick start

Install [elan](https://github.com/leanprover/elan) (the Lean version manager), then clone and build. Lake reads `lean-toolchain` (`leanprover/lean4:v4.31.0`) automatically. Install `fd-find` and AWS CLI v2 if you want the `find` and SigV4 CLI tests to run without skipping.

```bash
git clone https://github.com/ptiwariml/proven-loop.git
cd proven-loop

# Build the CLI (fails on any warning)
lake build --wfail

# Run the test suite (47 test groups)
lake test

# Run the interactive TUI PTY integration test
python3 scripts/test-tui-pty.py .lake/build/bin/proven-loop

# Build all Lean 4 proofs and run the whole-package axiom audit
lake build --wfail LeanAgentProofs
lake env lean proofs/Axioms.lean

# Replay every proof module through the independent kernel checker
lake env leanchecker LeanAgentProofs

# Run the mutation check (breaks Policy.readOnly and confirms the proof build fails)
./scripts/mutation-check.sh

# Validate the recorded fixture trace
.lake/build/bin/proven-loop --check-trace fixtures/sample-trace.jsonl
```

## Running with xAI

The default provider is xAI with model `grok-4.3`. Other provider protocols (OpenAI Chat Completions, OpenAI Responses, Anthropic Messages, Google Gemini, Amazon Bedrock) and the terminal UI are included. Offline tests verify all five non-xAI provider protocols through the read-only gate against local mock HTTP servers; live API calls to non-xAI providers are not verified in CI or release checks.

```bash
export XAI_API_KEY="your-key-here"

# Print mode with default policy (allow writes, log everything to trace.jsonl)
.lake/build/bin/proven-loop -p --provider xai --model grok-4.3 --thinking off --offline \
  --trace trace.jsonl \
  "Create hello.txt containing 'hello world' and report its byte count."

# Read-only mode (denies write, edit, bash, and any unregistered tool)
.lake/build/bin/proven-loop -p --provider xai --model grok-4.3 --thinking off --offline \
  --policy read-only --trace readonly-trace.jsonl \
  "List the files in this directory."

# Check a recorded trace for structural invariants
.lake/build/bin/proven-loop --check-trace trace.jsonl
```

## CLI flags

| Flag | Default | Description |
|---|---|---|
| `--policy <p>` | `allow-all` | Pre-execution gate policy: `allow-all` (or `allow-all-logged`), `read-only`, or `allowlist:t1,t2`. |
| `--max-steps <n>` | `50` | Stop after at most `n` assistant turns (`0` disables). |
| `--token-budget <n>` | `0` | Stop when cumulative tokens reach `n` (`0` disables). |
| `--max-cost <usd>` | `0` | Stop when cumulative model cost reaches `usd` dollars, such as `0.25` (`0` disables). |
| `--max-wall-ms <ms>` | `0` | Stop when elapsed wall time reaches `ms` milliseconds (`0` disables). |
| `--max-wall-sec <sec>` | `0` | Stop when elapsed wall time reaches `sec` seconds. |
| `--patience <n>` | `5` | Stop after `n` consecutive steps where all tool calls failed or were denied (`0` disables). |
| `--trace <path>` | none | Write redacted JSONL events (`proposal`, `decision`, `execution`, `stop`) to `path`. |
| `--check-trace <path>` | none | Validate a JSONL trace file and exit `0` if valid or `1` if invalid. |
| `--tools <list>` | `read,bash,edit,write` | Comma-separated active tools. Built-ins: `read`, `ls`, `find`, `grep`, `calc` (effect `read`), and `bash`, `write`, `edit` (effect `write`). |

All policy and stop settings can also be set in `settings.json` using `policy`, `maxSteps`, `tokenBudget`, `maxCostUsd`, `maxWallMs`, and `patience`.

## Architecture

- `LeanAgent/Gate.lean`: defines `Effect` (`read` or `write`), `ToolRegistry` (unregistered tools and missing labels default to `Effect.write`, so read-only mode fails closed), `Policy` (`allowAllLogged`, `readOnly`, `allowlist`), `Decision`, `decide`, `evaluateBatch`, and `executableCalls`.
- `LeanAgent/Stop.lean`: defines `StopConfig`, `LoopCounters`, `LoopStopReason`, `TurnOutcome`, `StopEvent`, `checkStop`, `advanceCounters`, and `stopStep`. Cost is tracked in micro-USD (`Nat`, where `1_000_000` equals `$1.00`) so proofs use exact integer arithmetic.
- `LeanAgent/Trace.lean`: defines `TraceEvent`, `gateTraceEvents`, `redactSecrets`, `checkTraceEvents`, `checkTraceJsonl`, and `makeTraceWriter`. Environment API keys and common token prefixes are scrubbed before any line is written to disk.
- `LeanAgent/CalcTool.lean`: a pure arithmetic tool (`calc`, effect `read`) showing how non-coding tools plug into the registry.
- `LeanAgent/Loop.lean`: runs schema validation, calls `beforeToolCall` hooks, re-validates the schema if an extension rewrote arguments, constructs `finalCall` with the rewritten arguments, logs and evaluates `finalCall` through `LeanAgent.decide`, and passes the proof witness `decide policy reg finalCall = .allow` inside `Preparation.prepared` into `executePrepared` (for both sequential and parallel batches). Truncated `.length` responses route through `failToolCallsFromTruncatedMessage` and `truncatedToolResult` without running any tool. Before each turn the loop calls `stopStep` with `.beforeTurn`; after each turn it calls `stopStep` with `.afterTurn`; on exit it emits a `stop` trace event. See [docs/STATECHART.md](docs/STATECHART.md) for the TLA+ statechart and Lean 4 proof lemma charts.

## What is proved

All 236 theorems in `proofs/LeanAgentProofs/` are audited against Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) by `proofs/Axioms.lean` and replayed by `lake env leanchecker LeanAgentProofs` in CI.

### Gate, loop preparation, and stop proofs (`Gate.lean` and `Stop.lean`)

- `decide_readOnly_denies_write`, `decide_readOnly_allows_read`, `decide_readOnly_allow_implies_read`, `decide_allowAllLogged`, `decide_allowlist_iff`: core policy semantics for `LeanAgent.decide`.
- `effectOf_unknown_is_write`, `effectOf_empty_is_write`, `decide_readOnly_denies_unknown`: fail-closed lookup guarantees that any unregistered tool has `Effect.write` and is denied under `Policy.readOnly`.
- `defaultRegistry_write_tools`, `defaultRegistry_read_tools`, `builtin_tools_effects`, `builtin_registry_agrees_with_defaultRegistry`: prove that every shipped built-in `AgentTool` constructor carries the expected `Effect` label and matches `defaultRegistry`.
- `readOnly_denies_bash_witness`: non-vacuity witness showing `bash` is denied under `Policy.readOnly`.
- `decide_args_independent`, `decide_readOnly_rewritten_no_write`: prove that extension argument rewrites do not change the gate verdict and cannot admit a write under `Policy.readOnly`.
- `preparation_prepared_implies_allowed`, `preparation_readOnly_implies_read`: prove that every `Preparation.prepared` value reaching `executePrepared` (sequential or parallel) was allowed by `LeanAgent.decide` and has `Effect.read` under `Policy.readOnly`.
- `executableCalls_only_allowed`, `executableCalls_readOnly_no_write`: prove that batch filtering retains only allowed calls and admits no writes under `Policy.readOnly`.
- `truncatedToolResult_never_executes`: proves that truncated `.length` responses return error results with `durationMs = none`.
- `gateTraceEvents_length`, `gateTraceEvents_complete`: every proposed call produces a matching `.proposal` and `.decision` event in `gateTraceEvents`.
- `checkStop_maxSteps_fires`, `checkStop_tokenBudget_fires`, `advanceCounters_steps_succ`, `advanceCounters_patience`, `stopStep_afterTurn_steps`, `stopStep_afterTurn_patience`, `stopStep_beforeTurn_maxSteps`, `runStopTurns_steps_le_maxSteps`, `runStopTurns_from_zero_le_maxSteps`, `runStopTurns_stops_within_maxSteps`: prove step bounds, patience tracking, and termination within `maxSteps` over the shipped `stopStep` function.

### Upstream proofs

All 156 upstream theorems in `proofs/LeanAgentProofs/` (compaction, transcript tool-call pairing, session JSON round trips, head/tail truncation, provider headers, Bedrock, system snapshots, and tool-call batch termination) remain intact and are audited and replayed by `leanchecker` together with the new proofs (236 theorems total).

## What is NOT proved

The trusted computing base includes everything outside the pure Lean functions:

- The Lean 4 compiler, runtime, and kernel.
- The `IO` shell in `LeanAgent/Loop.lean`, `AgentSession.lean`, `Tui.lean`, and `Main.lean`. That includes trusting `runLoop` to call `stopStep` once per turn, trusting task scheduling in `executeParallel`, and trusting that `failToolCallsFromTruncatedMessage` never invokes `tool.execute`.
- Tool implementations and OS effects: `bash`, filesystem reads and writes, `curl` HTTP calls, and external `rg` and `fd` binaries.
- Tool effect accuracy for custom or extension-registered tools: if a custom tool mislabels a mutating action as `Effect.read`, the gate trusts that label.
- Extension processes invoked over IPC (their rewritten arguments are re-validated and re-gated, while their own side effects run outside the gate).
- Model providers, network transport, and model outputs. Live API calls to non-xAI providers (OpenAI, Anthropic, Google Gemini, Amazon Bedrock) are not verified; only offline mock-server tests run for those providers.
- `checkSchema` in `LeanAgent/Validate.lean`, which is a `partial def`.

## Attribution and License

`proven-loop` uses a split license layout to preserve upstream attribution accurately:

- **New code and modifications** authored for `proven-loop` (`LeanAgent/Gate.lean`, `LeanAgent/Stop.lean`, `LeanAgent/Trace.lean`, `LeanAgent/CalcTool.lean`, `proofs/LeanAgentProofs/Gate.lean`, `proofs/LeanAgentProofs/Stop.lean`, `scripts/mutation-check.sh`, `scripts/test-tui-pty.py`, `fixtures/`, `docs/STATECHART.md`, `docs/statechart/`, `.github/workflows/ci.yml`, and modifications to existing files) are licensed under the **MITNC-1.0 License** (`LICENSE`), Copyright (c) 2026 Praveen Tiwari.
- **Derived upstream code** from [aws-samples/sample-minimal-lean-agent](https://github.com/aws-samples/sample-minimal-lean-agent) (commit `642ebb3`) remains under the **MIT-0 License** (`LICENSE-UPSTREAM-MIT-0`) and `NOTICE`.
- **Ported pi architecture and strings** remain attributed under the **MIT License** in `THIRD-PARTY-LICENSES`.
