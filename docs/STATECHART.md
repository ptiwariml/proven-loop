# Proven Loop statechart and proof charts

This reference documents the checked TLA+ control-flow model of `proven-loop` and the Lean 4 lemma dependency charts for its core gate and stop theorems.

## Runtime statechart (TLA+)

![Proven Loop runtime statechart](statechart/statechart.svg)

```mermaid
---
title: "Proven Loop runtime statechart"
---
stateDiagram-v2
  state "Legend" as legend {
    lg0: Setup
    lg1: Loop
    lg2: Gate
    lg3: Execution
    lg4: Terminal
  }
  class lg0 blue
  class lg1 teal
  class lg2 orange
  class lg3 purple
  class lg4 tan
  s0: Start
  s1: Check stop bounds
  s2: Stream model turn
  s3: Stopped (bound or error)
  s4: Fail truncated calls
  s5: Prepare batch call
  s6: Stopped (completed)
  s7: Gate proposed call
  s8: Record turn counters
  s9: Execute allowed batch
  s10: Gate rewritten call
  [*] --> s0
  s0 --> s1: begin run
  s1 --> s2: bounds within limit
  s1 --> s3: budget or wall time reached or patience limit reached or max steps reached
  s2 --> s4: response hit length limit
  s2 --> s5: model proposes tool batch
  s2 --> s3: provider error or abort
  s2 --> s6: model finishes without tools
  s4 --> s8: fail calls without executing
  s5 --> s7: prepare next call
  s7 --> s9: gate allows last call or gate denies write (run allowed)
  s7 --> s10: extension rewrites arguments
  s7 --> s5: gate allows call (more in batch) or gate denies write (more in batch)
  s7 --> s8: gate denies all calls
  s8 --> s1: turn succeeded or turn failed or denied
  s9 --> s8: parallel batch finishes
  s10 --> s9: gate allows last call or gate denies write (run allowed)
  s10 --> s5: gate allows call (more in batch) or gate denies write (more in batch)
  s10 --> s8: gate denies all calls
  class s0 blue
  class s1 teal
  class s2 teal
  class s3 tan
  class s4 orange
  class s5 orange
  class s6 tan
  class s7 orange
  class s8 teal
  class s9 purple
  class s10 orange
```

## State mapping to Lean code

| Chart state | TLA+ `phase` | Lean code |
|---|---|---|
| Start | `init` | `runAgentLoop` entry in `LeanAgent/Loop.lean` |
| Check stop bounds | `stop_check` | `stopStep config.stopConfig counters (.beforeTurn elapsed)` in `LeanAgent/Stop.lean` |
| Stream model turn | `model` | `streamAssistantResponse` in `LeanAgent/Loop.lean` |
| Fail truncated calls | `fail_truncated` | `failToolCallsFromTruncatedMessage` and `truncatedToolResult` in `LeanAgent/Loop.lean` |
| Prepare batch call | `prepare` | `prepareToolCall` loop in `executeSequential` and `executeParallel` |
| Gate proposed call | `gate` (`rewritten = FALSE`) | `evaluateBatch` and `LeanAgent.decide` in `LeanAgent/Gate.lean` |
| Gate rewritten call | `gate` (`rewritten = TRUE`) | `beforeToolCall` rewrite, `validateToolArguments`, and `LeanAgent.decide` on `finalCall` |
| Execute allowed batch | `execute_parallel` | `executePrepared` in `executeSequential` and `executeParallel` (requires `hAllow`) |
| Record turn counters | `record_turn` | `stopStep config.stopConfig counters (.afterTurn outcome)` in `LeanAgent/Stop.lean` |
| Stopped (completed) | `stopped` (`stopReason = "completed"`) | `config.onTrace (.stop .completed counters ts)` |
| Stopped (bound or error) | `stopped` (all other `stopReason` values) | `config.onTrace (.stop stopReason counters ts)` |

## Checked TLA+ invariants

TLC checks seven safety invariants and deadlock freedom on [docs/statechart/ProvenLoop.tla](statechart/ProvenLoop.tla) with [docs/statechart/ProvenLoop.cfg](statechart/ProvenLoop.cfg) (`MaxSteps = 2`, `Patience = 1`, `MaxBatch = 2`, policies `allow_all` and `read_only`, tool effects `read` and `write`).

1. `TypeOK`: every state variable stays within its declared domain.
2. `ReadOnlyBlocksWrites`: under `read_only`, no batch containing a `write` tool enters `execute_parallel`, and `badWriteExec` remains `FALSE`.
3. `ExecutedWasAllowed`: every step in `execute_parallel` has `allowedCount > 0`, and `badUnallowedExec` remains `FALSE`.
4. `EveryProposalHasDecision`: no transition enters `execute_parallel`, `fail_truncated`, `record_turn`, `stop_check`, or `stopped` with an undecided proposal.
5. `TruncatedNeverExecutes`: in `fail_truncated`, `allowedCount = 0`, `allowedHasWrite = FALSE`, and `pendingDecision = FALSE`.
6. `StepsWithinBound`: `steps <= MaxSteps` holds in every reachable state.
7. `SingleStopAtEnd`: `stopCount` is `0` before `stopped` and `1` in `stopped`, with a non-empty `stopReason`.

### TLC verification results

Run with TLC2 Version 2.19 (`tla2tools.jar` v1.8.0, SHA-256 `660e7b331afbf57249801377f8352d12d953c838bf94e1dedd6b4c42bc6766c8`):

- States generated: 406
- Distinct states: 264
- Search depth: 14
- Errors found: 0 (all 7 invariants and deadlock checks passed)
- Action coverage: every action in `Next` fired at least once under `-coverage 1`
- Negative control: removing the `read_only` guard in `GateAllows` caused TLC to fail with exit code 12 (`Invariant ReadOnlyBlocksWrites is violated`)

CI runs TLC on every push and pull request in `.github/workflows/ci.yml`.

## Lean 4 proof lemma charts

The repository pins Lean `v4.31.0` to stay aligned with upstream `aws-samples/sample-minimal-lean-agent`. Because the `statechart` Lean extractor requires Lean `v4.34.1`, these charts were generated by running `statechart` against a temporary copy of `proofs/LeanAgentProofs/Gate.lean` and `proofs/LeanAgentProofs/Stop.lean` under Lean `v4.34.1`. Both files compile with zero warnings under both `v4.31.0` and `v4.34.1`.

### Gate preparation soundness (`preparation_readOnly_implies_read`)

![Gate lemma chart](statechart/gate-lemmas.svg)

```mermaid
---
title: "preparation_readOnly_implies_read - lemmas"
---
flowchart TD
  n0("Under Policy.readOnly, any Preparation.prepared value reaching…<br/>preparation_readOnly_implies_read")
  n1["Under Policy.readOnly, an allow decision implies the tool has…<br/>decide_readOnly_allow_implies_read"]
  n2["Under Policy.readOnly, no call whose registry effect is…<br/>decide_readOnly_denies_write"]
  n0 --> n1
  n1 --> n2
  subgraph lg ["Legend"]
    lg0["Theorem"]
    lg1["Arrows mean uses"]
  end
  classDef target fill:#e8f2ff,stroke:#1680f3,stroke-width:2.5px,color:#0d4ea6
  classDef note fill:#fafafa,stroke:#d4d4d8,stroke-width:1px,color:#52525b
  class n0 target
  class lg0 target
  class lg1 note
```

### Loop stop bound (`runStopTurns_stops_within_maxSteps`)

![Stop lemma chart](statechart/stop-lemmas.svg)

```mermaid
---
title: "runStopTurns_stops_within_maxSteps - lemmas"
---
flowchart TD
  n0("Any sequence of more than cfg.maxSteps - c.steps turns driven…<br/>runStopTurns_stops_within_maxSteps")
  n1["When maxSteps #62; 0 and c.steps #62;= cfg.maxSteps, checkStop fires…<br/>checkStop_maxSteps_fires"]
  n2["Once c.steps ≥ cfg.maxSteps (with cfg.maxSteps #62; 0), stopStep…<br/>stopStep_beforeTurn_maxSteps"]
  n3["foldl_foldStopTurn_preserves_stopped"]
  n0 --> n2
  n0 --> n3
  n2 --> n1
  subgraph lg ["Legend"]
    lg0["Theorem"]
    lg1["Arrows mean uses"]
  end
  classDef target fill:#e8f2ff,stroke:#1680f3,stroke-width:2.5px,color:#0d4ea6
  classDef note fill:#fafafa,stroke:#d4d4d8,stroke-width:1px,color:#52525b
  class n0 target
  class lg0 target
  class lg1 note
```

A full proof-tree drill-down for `runStopTurns_stops_within_maxSteps` is rendered in [docs/statechart/stop-proof.svg](statechart/stop-proof.svg) from [docs/statechart/stop-proof.mmd](statechart/stop-proof.mmd).

## What the model leaves out

- Steering and follow-up message queues and `finishTurn` continuation hooks.
- The `allowlist` policy name matching (covered by `decide_allowlist_iff` in Lean).
- Concrete token, micro-USD cost, and wall-clock millisecond arithmetic (abstracted as a nondeterministic branch in `StopByBudgetOrTime`).
- Tool implementations, OS side effects, extension IPC side effects, and provider network I/O.
- Hidden transitions in `view.mjs`: the `Done` no-op self-loop in terminal states and intermediate steps within `execute_parallel` return `null` so the chart omits self-loops.

## How to regenerate

Run TLC against the checked-in spec (requires Java 21+ and `tla2tools.jar` v1.8.0):

```bash
java -XX:+UseParallelGC -cp tla2tools.jar tlc2.TLC \
  -workers 1 \
  -coverage 1 \
  -config docs/statechart/ProvenLoop.cfg \
  docs/statechart/ProvenLoop.tla
```

To regenerate `docs/statechart/chart.mmd` with the `statechart` script:

```bash
TLA2TOOLS=/path/to/tla2tools.jar JAVA="$(which java)" \
  statechart docs/statechart/ProvenLoop.tla \
  --config docs/statechart/ProvenLoop.cfg \
  --view docs/statechart/view.mjs \
  --out /tmp/proven-loop-statechart-out
```

To regenerate the Lean 4 lemma charts, copy the repository to a temporary folder, set its `lean-toolchain` to `leanprover/lean4:v4.34.1`, build `LeanAgentProofs.Gate` and `LeanAgentProofs.Stop`, and run `statechart` on `LeanAgentProofs.preparation_readOnly_implies_read` and `LeanAgentProofs.runStopTurns_stops_within_maxSteps`.

To re-render the SVGs, pass each `.mmd` file to `pele@1.9.0` with `{ limit: 1_000_000, outputLimit: 8_000_000, maxEdges: 10_000 }` and embed the light and dark CSS rules inside the root `<svg>`.
