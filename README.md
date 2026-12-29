# proven-loop

`proven-loop` is a general-purpose LLM agent loop written in Lean 4. It derives from [aws-samples/sample-minimal-lean-agent](https://github.com/aws-samples/sample-minimal-lean-agent) (commit `642ebb3`), which is itself a Lean 4 port of the [pi](https://github.com/badlogic/pi-mono) coding agent.

Every tool call passes through a pure pre-execution gate (`LeanAgent.decide`), every turn runs through a pure stop-bookkeeping transition (`LeanAgent.stopStep`), and every proposal, decision, execution, and stop event can be logged to a redacted JSONL trace. Machine-checked Lean 4 theorems cover the same pure functions that the runtime loop calls.

## Quick start

Install [elan](https://github.com/leanprover/elan) (the Lean version manager), then clone and build. Lake reads `lean-toolchain` (`leanprover/lean4:v4.31.0`) automatically.

```bash
git clone https://github.com/ptiwariml/proven-loop.git
cd proven-loop

# Build the CLI (fails on any warning)
lake build --wfail

# Run the test suite (45 test groups)
lake test

# Build all Lean 4 proofs and run the whole-package axiom audit
lake build --wfail LeanAgentProofs
lake env lean proofs/Axioms.lean

# Replay the gate and stop proofs through the independent kernel checker
lake env leanchecker LeanAgentProofs.Gate LeanAgentProofs.Stop

# Run the mutation check (breaks Policy.readOnly and confirms the proof build fails)
./scripts/mutation-check.sh

# Validate the recorded fixture trace
.lake/build/bin/proven-loop --check-trace fixtures/sample-trace.jsonl
```

## Running with xAI

The default provider is xAI with model `grok-4.3`. Other providers (Anthropic, OpenAI, Google Gemini, Amazon Bedrock, Groq, OpenRouter) and the terminal UI remain available.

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
| `--tools <list>` | `read,bash,edit,write` | Comma-separated active tools. Available built-ins: `read`, `ls`, `find`, `grep`, `calc` (effect `read`), and `bash`, `write`, `edit` (effect `write`). |

All policy and stop settings can also be set in `settings.json` using `policy`, `maxSteps`, `tokenBudget`, `maxCostUsd`, `maxWallMs`, and `patience`.

## Architecture

- `LeanAgent/Gate.lean`: defines `Effect` (`read` or `write`), `ToolRegistry` (unregistered tools default to `write`), `Policy` (`allowAllLogged`, `readOnly`, `allowlist`), `Decision`, `decide`, `evaluateBatch`, and `executableCalls`.
- `LeanAgent/Stop.lean`: defines `StopConfig`, `LoopCounters`, `LoopStopReason`, `TurnOutcome`, `StopEvent`, `checkStop`, `advanceCounters`, and `stopStep`. Cost is tracked in micro-USD (`Nat`, where `1_000_000` equals `$1.00`) so proofs use exact integer arithmetic.
- `LeanAgent/Trace.lean`: defines `TraceEvent`, `gateTraceEvents`, `redactSecrets`, `checkTraceEvents`, `checkTraceJsonl`, and `makeTraceWriter`. Environment API keys and common token prefixes are scrubbed before any line is written to disk.
- `LeanAgent/CalcTool.lean`: a small pure arithmetic tool (`calc`, effect `read`) showing how non-coding tools plug into the registry.
- `LeanAgent/Loop.lean`: runs schema validation, calls `beforeToolCall` hooks, re-validates the schema if an extension rewrote arguments, calls `LeanAgent.decide`, and passes the proof witness `decide policy reg call = .allow` into `executePrepared`. Before each turn it calls `stopStep` with `.beforeTurn`; after each turn it calls `stopStep` with `.afterTurn`; on exit it emits a `stop` trace event. See [docs/STATECHART.md](docs/STATECHART.md) for the checked TLA+ control-flow statechart.

## What is proved

All theorems live in `proofs/LeanAgentProofs/` and are checked against Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) by `proofs/Axioms.lean`.

### New proofs (`Gate.lean` and `Stop.lean`)

- `decide_readOnly_denies_write`: under `Policy.readOnly`, any call whose registry effect is `Effect.write` has `isAllow = false`.
- `decide_readOnly_allows_read`: under `Policy.readOnly`, any call whose registry effect is `Effect.read` returns `.allow`.
- `decide_allowAllLogged`: under `Policy.allowAllLogged`, every call returns `.allow`.
- `decide_allowlist_iff`: under `Policy.allowlist allowed`, a call is allowed if and only if its name is in `allowed`.
- `effectOf_unknown_is_write`: any tool name absent from `reg.entries` has effect `Effect.write` (fail-closed).
- `defaultRegistry_write_tools` and `defaultRegistry_read_tools`: confirm the built-in tool classifications.
- `readOnly_denies_bash_witness`: non-vacuity witness showing `bash` is denied under `Policy.readOnly`.
- `executableCalls_only_allowed`: every call in `executableCalls (evaluateBatch policy reg calls)` has `decision = .allow`.
- `executableCalls_readOnly_no_write`: under `Policy.readOnly`, every call in `executableCalls` has `Effect.read`.
- `gateTraceEvents_length` and `gateTraceEvents_complete`: every proposed call produces a matching `.proposal` and `.decision` event in `gateTraceEvents`.
- `checkStop_maxSteps_fires` and `checkStop_tokenBudget_fires`: confirm the bound checks fire when counters reach their limits.
- `advanceCounters_steps_succ` and `advanceCounters_patience`: confirm step increments and patience streak resets.
- `stopStep_afterTurn_steps` and `stopStep_afterTurn_patience`: `stopStep` on `.afterTurn` increments `steps` by 1, returns `none`, and updates `consecutiveFailures`.
- `stopStep_beforeTurn_maxSteps`: once `steps >= maxSteps` (with `maxSteps > 0`), `stopStep` on `.beforeTurn` returns `some (.maxSteps cfg.maxSteps)` without incrementing `steps`.
- `runStopTurns_steps_le_maxSteps`, `runStopTurns_from_zero_le_maxSteps`, and `runStopTurns_stops_within_maxSteps`: iterating the shipped `stopStep` function via `List.foldl` keeps `steps <= maxSteps` and returns a stop reason within `maxSteps` turns.

### Upstream proofs

All 156 upstream theorems in `proofs/LeanAgentProofs/` (compaction, transcript tool-call pairing, session JSON round trips, head/tail truncation, provider headers, Bedrock, system snapshots, and tool-call batch termination) remain intact and are audited together with the new proofs (226 theorems total in `LeanAgentProofs`).

## What is NOT proved

The trusted computing base includes everything outside the pure Lean functions:

- The Lean 4 compiler, runtime, and kernel.
- The `IO` shell in `LeanAgent/Loop.lean`, `AgentSession.lean`, and `Main.lean`. That includes trusting `runLoop` to call `stopStep` once per turn and trusting concurrency in `executeParallel`.
- Tool implementations and OS effects: `bash`, filesystem reads/writes, `curl` HTTP calls, and external `rg`/`fd` binaries.
- Extension processes invoked over IPC (their rewritten arguments are re-validated and re-gated, while their own side effects run outside the gate).
- Model providers, network transport, and model outputs.
- `checkSchema` in `LeanAgent/Validate.lean`, which is a `partial def`.

## Attribution and License

`proven-loop` uses a split license layout to preserve upstream attribution accurately:

- **New code and modifications** authored for `proven-loop` (`LeanAgent/Gate.lean`, `LeanAgent/Stop.lean`, `LeanAgent/Trace.lean`, `LeanAgent/CalcTool.lean`, `proofs/LeanAgentProofs/Gate.lean`, `proofs/LeanAgentProofs/Stop.lean`, `scripts/mutation-check.sh`, `fixtures/`, `.github/workflows/ci.yml`, and modifications to existing files) are licensed under the **MITNC-1.0 License** (`LICENSE`), Copyright (c) 2026 Praveen Tiwari.
- **Derived upstream code** from [aws-samples/sample-minimal-lean-agent](https://github.com/aws-samples/sample-minimal-lean-agent) (commit `642ebb3`) remains under the **MIT-0 License** (`LICENSE-UPSTREAM-MIT-0`) and `NOTICE`.
- **Ported pi architecture and strings** remain attributed under the **MIT License** in `THIRD-PARTY-LICENSES`.
