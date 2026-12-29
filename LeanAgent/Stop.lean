-- Copyright (c) 2026 Praveen Tiwari
-- SPDX-License-Identifier: LicenseRef-MITNC-1.0

import LeanAgent.Core

/-! Pure loop stop conditions and counters.

All budget and bound checks use exact `Nat` arithmetic (cost is tracked in micro-USD:
`1_000_000 = $1.00`) so proofs avoid floating-point edge cases. -/
namespace LeanAgent
open Lean

set_option autoImplicit false

/-- Configurable loop bounds. Zero disables an individual bound. -/
structure StopConfig where
  /-- Maximum assistant turns (default 50; 0 disables). -/
  maxSteps : Nat := 50
  /-- Maximum cumulative tokens across turns (0 disables). -/
  maxTokens : Nat := 0
  /-- Maximum cumulative cost in micro-USD (1_000_000 = $1.00; 0 disables). -/
  maxCostMicroUsd : Nat := 0
  /-- Maximum wall-clock time in milliseconds (0 disables). -/
  maxWallMs : Nat := 0
  /-- Maximum consecutive failed/denied steps (default 5; 0 disables). -/
  patience : Nat := 5
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Runtime counters checked before each assistant turn. -/
structure LoopCounters where
  steps : Nat := 0
  totalTokens : Nat := 0
  costMicroUsd : Nat := 0
  elapsedMs : Nat := 0
  consecutiveFailures : Nat := 0
  deriving BEq, DecidableEq, Repr, Inhabited

instance : ToJson LoopCounters where
  toJson c := obj [
    ("steps", toJson c.steps),
    ("totalTokens", toJson c.totalTokens),
    ("costMicroUsd", toJson c.costMicroUsd),
    ("elapsedMs", toJson c.elapsedMs),
    ("consecutiveFailures", toJson c.consecutiveFailures)
  ]

/-- Why the agent loop stopped. -/
inductive LoopStopReason where
  | completed
  | maxSteps (limit : Nat)
  | tokenBudget (used limit : Nat)
  | costBudget (usedMicroUsd limitMicroUsd : Nat)
  | wallTime (elapsedMs limitMs : Nat)
  | patience (streak limit : Nat)
  | aborted
  | providerError (message : String)
  deriving BEq, DecidableEq, Repr, Inhabited

def LoopStopReason.kind : LoopStopReason → String
  | .completed => "completed"
  | .maxSteps _ => "max_steps"
  | .tokenBudget _ _ => "token_budget"
  | .costBudget _ _ => "cost_budget"
  | .wallTime _ _ => "wall_time"
  | .patience _ _ => "patience"
  | .aborted => "aborted"
  | .providerError _ => "provider_error"

def LoopStopReason.toString : LoopStopReason → String
  | .completed => "completed"
  | .maxSteps limit => s!"max_steps (limit={limit})"
  | .tokenBudget used limit => s!"token_budget (used={used}, limit={limit})"
  | .costBudget used limit => s!"cost_budget (usedMicroUsd={used}, limitMicroUsd={limit})"
  | .wallTime elapsed limit => s!"wall_time (elapsedMs={elapsed}, limitMs={limit})"
  | .patience streak limit => s!"patience (streak={streak}, limit={limit})"
  | .aborted => "aborted"
  | .providerError msg => s!"provider_error ({msg})"

instance : ToString LoopStopReason := ⟨LoopStopReason.toString⟩

instance : ToJson LoopStopReason where
  toJson r := match r with
    | .completed => obj [("kind", toJson "completed")]
    | .maxSteps limit => obj [("kind", toJson "max_steps"), ("limit", toJson limit)]
    | .tokenBudget used limit => obj [("kind", toJson "token_budget"), ("used", toJson used), ("limit", toJson limit)]
    | .costBudget used limit => obj [("kind", toJson "cost_budget"), ("usedMicroUsd", toJson used), ("limitMicroUsd", toJson limit)]
    | .wallTime elapsed limit => obj [("kind", toJson "wall_time"), ("elapsedMs", toJson elapsed), ("limitMs", toJson limit)]
    | .patience streak limit => obj [("kind", toJson "patience"), ("streak", toJson streak), ("limit", toJson limit)]
    | .aborted => obj [("kind", toJson "aborted")]
    | .providerError msg => obj [("kind", toJson "provider_error"), ("message", toJson msg)]

/-- Pure stop-condition check run before each turn. -/
def checkStop (cfg : StopConfig) (c : LoopCounters) : Option LoopStopReason :=
  if cfg.maxSteps > 0 && c.steps >= cfg.maxSteps then
    some (.maxSteps cfg.maxSteps)
  else if cfg.maxTokens > 0 && c.totalTokens >= cfg.maxTokens then
    some (.tokenBudget c.totalTokens cfg.maxTokens)
  else if cfg.maxCostMicroUsd > 0 && c.costMicroUsd >= cfg.maxCostMicroUsd then
    some (.costBudget c.costMicroUsd cfg.maxCostMicroUsd)
  else if cfg.maxWallMs > 0 && c.elapsedMs >= cfg.maxWallMs then
    some (.wallTime c.elapsedMs cfg.maxWallMs)
  else if cfg.patience > 0 && c.consecutiveFailures >= cfg.patience then
    some (.patience c.consecutiveFailures cfg.patience)
  else
    none

/-- Pure counter update applied after each assistant turn. -/
def advanceCounters (c : LoopCounters) (stepTokens stepCostMicroUsd elapsedMs : Nat)
    (stepFailed : Bool) : LoopCounters :=
  { steps := c.steps + 1
    totalTokens := c.totalTokens + stepTokens
    costMicroUsd := c.costMicroUsd + stepCostMicroUsd
    elapsedMs := elapsedMs
    consecutiveFailures := if stepFailed then c.consecutiveFailures + 1 else 0 }

/-- Convert a USD `Float` cost into micro-USD `Nat`. Negative or NaN values clamp to 0. -/
def usdToMicroUsd (usd : Float) : Nat :=
  if usd <= 0.0 || usd.isNaN then 0
  else (usd * 1000000.0).toUInt64.toNat

/-- Parse a decimal USD string (e.g. `"0.25"`, `"1"`, `"1.5"`) into micro-USD. -/
def parseUsdMicro? (s : String) : Option Nat :=
  let t := s.trimAscii.toString
  if t.isEmpty then none
  else match t.splitOn "." with
  | [whole] => whole.toNat?.map (· * 1000000)
  | [whole, frac] => do
    let w ← if whole.isEmpty then some 0 else whole.toNat?
    let fStr := if frac.length >= 6 then (frac.take 6).toString else frac ++ String.ofList (List.replicate (6 - frac.length) '0')
    let f ← fStr.toNat?
    return w * 1000000 + f
  | _ => none

/-- Per-turn accounting input recorded after an assistant turn finishes. -/
structure TurnOutcome where
  tokens : Nat := 0
  costMicroUsd : Nat := 0
  elapsedMs : Nat := 0
  failed : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Events handled by the pure stop-bookkeeping transition `stopStep`. -/
inductive StopEvent where
  /-- Check bounds before starting an assistant turn, updating `elapsedMs`. -/
  | beforeTurn (elapsedMs : Nat)
  /-- Advance counters after an assistant turn completes. -/
  | afterTurn (outcome : TurnOutcome)
  deriving BEq, DecidableEq, Repr

/-- Pure per-turn stop bookkeeping called by `runLoop` before and after each turn.
On `beforeTurn`, updates `elapsedMs` and checks all configured bounds.
On `afterTurn`, advances the counters by one turn. -/
def stopStep (cfg : StopConfig) (c : LoopCounters) : StopEvent → LoopCounters × Option LoopStopReason
  | .beforeTurn elapsedMs =>
    let c' := { c with elapsedMs := elapsedMs }
    (c', checkStop cfg c')
  | .afterTurn o =>
    (advanceCounters c o.tokens o.costMicroUsd o.elapsedMs o.failed, none)

end LeanAgent
