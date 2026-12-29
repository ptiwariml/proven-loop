# proven-loop control-flow statechart

This reference document maps the control flow of `LeanAgent.runLoop` to a checked TLA+ specification and to the Lean 4 functions and theorems in this repository.

## What the chart shows

The chart traces one agent run from start to exit across both `allow-all-logged` and `read-only` policies. Each turn checks stop bounds, calls the model, gates any proposed tool call (including re-gating after an extension rewrites arguments), executes only calls that hold an `allow` proof, records the turn counters and trace events, and loops until completion, a bound, or a provider error or abort.

![proven-loop control-flow statechart](statechart/statechart.svg)

## Mermaid source

Generated from TLC's checked state graph via `docs/statechart/view.mjs` (10 operator states, 16 arrows).

```mermaid
---
title: proven-loop agent control flow
---
stateDiagram-v2
  state "Idle" as s0
  state "Checking stop bounds" as s1
  state "Waiting on model" as s2
  state "Stopped: bound reached" as s3
  state "Stopped: completed" as s4
  state "Stopped: error or abort" as s5
  state "Gating tool call" as s6
  state "Re-gating rewritten call" as s7
  state "Executing allowed call" as s8
  state "Recording turn and trace" as s9
  [*] --> s0
  s0 --> s1: start run
  s1 --> s2: within bounds
  s1 --> s3: budget or wall time reached
  s2 --> s4: model finishes with no tool calls
  s2 --> s5: provider error or abort
  s2 --> s6: model proposes tool call
  s6 --> s7: extension rewrites arguments
  s6 --> s8: gate allows call
  s6 --> s9: gate denies write [read-only]
  s7 --> s8: gate allows call
  s8 --> s9: run tool with allow proof
  s7 --> s9: gate denies write [read-only]
  s9 --> s1: advance counters [increment patience]
  s9 --> s1: advance counters [reset patience]
  s1 --> s3: patience limit reached
  s1 --> s3: max steps reached
  class s0 tan
  class s1 blue
  class s2 blue
  class s3 orange
  class s4 orange
  class s5 orange
  class s6 purple
  class s7 purple
  class s8 teal
  class s9 blue
```

## Mapping to Lean 4 code and proofs

### Actions

| TLA+ action | Lean function or site |
|---|---|
| `StartRun` | `LeanAgent.runAgentLoop` / `LeanAgent.runLoop` (`LeanAgent/Loop.lean`) |
| `StopCheckPass`, `StopByMaxSteps`, `StopByPatience`, `StopByBudgetOrTime` | `LeanAgent.stopStep cfg c (.beforeTurn elapsedMs)` and `LeanAgent.checkStop` (`LeanAgent/Stop.lean`) |
| `ModelCompletes`, `ModelErrorsOrAborts`, `ModelProposesCall` | `streamAssistantResponse` in `LeanAgent.runLoop` (`LeanAgent/Loop.lean`) |
| `ExtensionRewritesCall` | `config.beforeToolCall` and schema re-validation in `prepareToolCall` (`LeanAgent/Loop.lean`) |
| `GateAllows`, `GateDenies` | `LeanAgent.decide` (`LeanAgent/Gate.lean`) and `prepareToolCall` (`LeanAgent/Loop.lean`) |
| `ExecuteAllowed` | `executePrepared` with witness `decide policy reg call = .allow` (`LeanAgent/Loop.lean`) |
| `RecordTurnSuccess`, `RecordTurnFailure` | `LeanAgent.stopStep cfg c (.afterTurn outcome)` and `LeanAgent.advanceCounters` (`LeanAgent/Stop.lean`) |
| `Done` | Terminal exit emitting `TraceEvent.stop` in `LeanAgent.runLoop` (`LeanAgent/Loop.lean`) |

### Invariants

| TLA+ invariant | What it checks | Matching Lean theorems |
|---|---|---|
| `TypeOK` | Every state variable stays in its declared domain. | Enforced by Lean's type system in `LeanAgent/Gate.lean` and `LeanAgent/Stop.lean`. |
| `ReadOnlyBlocksWrites` | No write tool executes under `read-only`. | `decide_readOnly_denies_write`, `executableCalls_readOnly_no_write`, `readOnly_denies_bash_witness` (`proofs/LeanAgentProofs/Gate.lean`) |
| `ExecutedWasAllowed` | Every executed call had an `allow` gate decision. | `executableCalls_only_allowed` (`proofs/LeanAgentProofs/Gate.lean`) and the `_hAllow` proof parameter of `executePrepared` |
| `EveryProposalHasDecision` | Every proposed call receives a decision before execution or turn end. | `gateTraceEvents_length`, `gateTraceEvents_complete` (`proofs/LeanAgentProofs/Gate.lean`) |
| `StepsWithinBound` | `steps <= MaxSteps` holds in every reachable state. | `stopStep_beforeTurn_maxSteps`, `runStopTurns_steps_le_maxSteps`, `runStopTurns_from_zero_le_maxSteps`, `runStopTurns_stops_within_maxSteps` (`proofs/LeanAgentProofs/Stop.lean`) |
| `SingleStopAtEnd` | Zero stop events while running, and one stop event with a non-empty reason in terminal states. | Checked at runtime by `checkTraceEvents` and `checkTraceJsonl` (`LeanAgent/Trace.lean`) |

## TLC verification results

Checked with `docs/statechart/ProvenLoop.tla` and `docs/statechart/ProvenLoop.cfg` (`MaxSteps = 3`, `Patience = 2`, policies `allow_all` and `read_only`, tool effects `read` and `write`):

- States generated: 301
- Distinct states: 179
- Search depth: 18
- Errors found: 0 (all 6 invariants and deadlock checks passed)

The Lean 4 lemma chart from the `statechart` skill is omitted because that tool requires Lean `v4.34.1` and this repository is pinned to `leanprover/lean4:v4.31.0`.

## What the model leaves out

- Multi-call assistant turns and concurrent execution in `executeParallel`. The model runs one tool call per turn.
- Truncated model responses (`message.stopReason == .length`), which call `failToolCallsFromTruncatedMessage` and skip the gate without running any tool.
- Steering and follow-up message queues and `finishTurn` continuation hooks.
- The `allowlist` policy name matching (covered by `decide_allowlist_iff` in Lean).
- Concrete token, micro-USD cost, and wall-clock millisecond arithmetic (abstracted as a nondeterministic branch in `StopByBudgetOrTime`).
- Tool implementations, OS side effects, extension IPC side effects, and provider network I/O.
- Hidden self-loop in `view.mjs`: the `Done` no-op action in terminal states returns `null` so the chart omits self-loops on stopped states.

## How to regenerate

Run TLC against the checked-in spec (requires Java 21+ and `tla2tools.jar` v1.8.0):

```bash
java -XX:+UseParallelGC -cp tla2tools.jar tlc2.TLC \
  -workers 1 \
  -config docs/statechart/ProvenLoop.cfg \
  -dump dot,actionlabels /tmp/proven-loop-graph.dot \
  docs/statechart/ProvenLoop.tla
```

If you have the `statechart` skill script installed, you can regenerate `chart.mmd` directly into a fresh output directory:

```bash
statechart docs/statechart/ProvenLoop.tla \
  --config docs/statechart/ProvenLoop.cfg \
  --view docs/statechart/view.mjs \
  --out /tmp/proven-loop-statechart-out
```

To re-render `docs/statechart/statechart.svg`, pass `docs/statechart/chart.mmd` to `pele@1.9.0` with `{ limit: 1_000_000, outputLimit: 8_000_000, maxEdges: 10_000 }` and include the light/dark CSS block inside the root `<svg>`.
