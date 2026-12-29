-- Copyright (c) 2026 Praveen Tiwari
-- SPDX-License-Identifier: LicenseRef-MITNC-1.0

import LeanAgent.Stop

/-! Machine-checked properties of the pure stop bookkeeping (`LeanAgent.Stop`).

Every theorem here is stated directly over `checkStop`, `advanceCounters`, and `stopStep`
(the exact per-turn transition called by `runLoop`). -/
namespace LeanAgentProofs
open LeanAgent

set_option autoImplicit false

/-- When `maxSteps > 0` and `c.steps >= cfg.maxSteps`, `checkStop` fires `.maxSteps`. -/
theorem checkStop_maxSteps_fires (cfg : StopConfig) (c : LoopCounters)
    (hPos : cfg.maxSteps > 0) (hGe : c.steps ≥ cfg.maxSteps) :
    checkStop cfg c = some (.maxSteps cfg.maxSteps) := by
  unfold checkStop
  have hCond : (cfg.maxSteps > 0 && c.steps >= cfg.maxSteps) = true := by
    simp [hPos, hGe]
  simp [hCond]

/-- When `maxSteps` does not fire, `maxTokens > 0`, and `c.totalTokens >= cfg.maxTokens`,
`checkStop` fires `.tokenBudget`. -/
theorem checkStop_tokenBudget_fires (cfg : StopConfig) (c : LoopCounters)
    (hNoStep : cfg.maxSteps = 0 ∨ c.steps < cfg.maxSteps)
    (hPos : cfg.maxTokens > 0) (hGe : c.totalTokens ≥ cfg.maxTokens) :
    checkStop cfg c = some (.tokenBudget c.totalTokens cfg.maxTokens) := by
  unfold checkStop
  have h1 : (cfg.maxSteps > 0 && c.steps >= cfg.maxSteps) = false := by
    rcases hNoStep with h0 | hlt
    · simp [h0]
    · have : ¬(c.steps ≥ cfg.maxSteps) := by omega
      simp [this]
  have h2 : (cfg.maxTokens > 0 && c.totalTokens >= cfg.maxTokens) = true := by
    simp [hPos, hGe]
  simp [h1, h2]

/-- `advanceCounters` always increments `steps` by exactly 1. -/
theorem advanceCounters_steps_succ (c : LoopCounters) (tok cost elapsed : Nat) (failed : Bool) :
    (advanceCounters c tok cost elapsed failed).steps = c.steps + 1 := by
  rfl

/-- `advanceCounters` increments `consecutiveFailures` on a failed step and resets it to 0 otherwise. -/
theorem advanceCounters_patience (c : LoopCounters) (tok cost elapsed : Nat) (failed : Bool) :
    (advanceCounters c tok cost elapsed failed).consecutiveFailures =
      if failed then c.consecutiveFailures + 1 else 0 := by
  rfl

/-- `stopStep` on `.afterTurn` always increments `steps` by exactly 1 and returns `none`. -/
theorem stopStep_afterTurn_steps (cfg : StopConfig) (c : LoopCounters) (o : TurnOutcome) :
    (stopStep cfg c (.afterTurn o)).1.steps = c.steps + 1 ∧
      (stopStep cfg c (.afterTurn o)).2 = none := by
  exact ⟨rfl, rfl⟩

/-- `stopStep` on `.afterTurn` updates `consecutiveFailures` identically to `advanceCounters`. -/
theorem stopStep_afterTurn_patience (cfg : StopConfig) (c : LoopCounters) (o : TurnOutcome) :
    (stopStep cfg c (.afterTurn o)).1.consecutiveFailures =
      if o.failed then c.consecutiveFailures + 1 else 0 := by
  rfl

/-- Once `c.steps ≥ cfg.maxSteps` (with `cfg.maxSteps > 0`), `stopStep` on `.beforeTurn`
returns `some (.maxSteps cfg.maxSteps)` without incrementing `steps`. -/
theorem stopStep_beforeTurn_maxSteps (cfg : StopConfig) (c : LoopCounters) (elapsedMs : Nat)
    (hPos : cfg.maxSteps > 0) (hGe : c.steps ≥ cfg.maxSteps) :
    (stopStep cfg c (.beforeTurn elapsedMs)).1.steps = c.steps ∧
      (stopStep cfg c (.beforeTurn elapsedMs)).2 = some (.maxSteps cfg.maxSteps) := by
  refine ⟨rfl, ?_⟩
  unfold stopStep
  exact checkStop_maxSteps_fires cfg { c with elapsedMs := elapsedMs } hPos hGe

/-- Single-turn fold step over the shipped `stopStep` function: if already stopped, stays stopped;
otherwise runs `.beforeTurn` and, if not stopped, runs `.afterTurn`. -/
def foldStopTurn (cfg : StopConfig) (acc : LoopCounters × Option LoopStopReason)
    (turn : Nat × TurnOutcome) : LoopCounters × Option LoopStopReason :=
  match acc.2 with
  | some _ => acc
  | none =>
    match stopStep cfg acc.1 (.beforeTurn turn.1) with
    | (c1, some reason) => (c1, some reason)
    | (c1, none) => stopStep cfg c1 (.afterTurn turn.2)

/-- Iterating the shipped `stopStep` function over any sequence of turns via `List.foldl`. -/
def runStopTurns (cfg : StopConfig) (c : LoopCounters)
    (turns : List (Nat × TurnOutcome)) : LoopCounters × Option LoopStopReason :=
  turns.foldl (foldStopTurn cfg) (c, none)

private theorem foldl_foldStopTurn_preserves_stopped (cfg : StopConfig)
    (turns : List (Nat × TurnOutcome)) (c : LoopCounters) (reason : LoopStopReason) :
    turns.foldl (foldStopTurn cfg) (c, some reason) = (c, some reason) := by
  induction turns with
  | nil => rfl
  | cons t ts ih =>
    simp [List.foldl, foldStopTurn, ih]

/-- For any sequence of turns driven by `stopStep`, if `cfg.maxSteps > 0` and `c.steps ≤ cfg.maxSteps`,
the step count never exceeds `cfg.maxSteps`. -/
theorem runStopTurns_steps_le_maxSteps (cfg : StopConfig) (c : LoopCounters)
    (turns : List (Nat × TurnOutcome))
    (hPos : cfg.maxSteps > 0) (hLe : c.steps ≤ cfg.maxSteps) :
    (runStopTurns cfg c turns).1.steps ≤ cfg.maxSteps := by
  unfold runStopTurns
  induction turns generalizing c with
  | nil => exact hLe
  | cons t ts ih =>
    simp only [List.foldl, foldStopTurn]
    cases hCheck : (stopStep cfg c (.beforeTurn t.1)).2 with
    | some reason =>
      have hEq : stopStep cfg c (.beforeTurn t.1) = ((stopStep cfg c (.beforeTurn t.1)).1, some reason) := by
        cases hPair : stopStep cfg c (.beforeTurn t.1) with
        | mk c1 r1 =>
          rw [hPair] at hCheck
          simp at hCheck
          subst hCheck
          rfl
      rw [hEq]
      dsimp only
      rw [foldl_foldStopTurn_preserves_stopped]
      simpa [stopStep] using hLe
    | none =>
      have hLt : c.steps < cfg.maxSteps := by
        cases Nat.lt_or_ge c.steps cfg.maxSteps with
        | inl h => exact h
        | inr hGe =>
          have hFire := (stopStep_beforeTurn_maxSteps cfg c t.1 hPos hGe).2
          rw [hFire] at hCheck
          cases hCheck
      have hEq : stopStep cfg c (.beforeTurn t.1) = ((stopStep cfg c (.beforeTurn t.1)).1, none) := by
        cases hPair : stopStep cfg c (.beforeTurn t.1) with
        | mk c1 r1 =>
          rw [hPair] at hCheck
          simp at hCheck
          subst hCheck
          rfl
      rw [hEq]
      dsimp only
      have hAfter : stopStep cfg (stopStep cfg c (.beforeTurn t.1)).1 (.afterTurn t.2) =
          ((stopStep cfg (stopStep cfg c (.beforeTurn t.1)).1 (.afterTurn t.2)).1, none) := rfl
      rw [hAfter]
      apply ih
      change c.steps + 1 ≤ cfg.maxSteps
      omega

/-- Starting from initial counters (`steps = 0`) with `cfg.maxSteps > 0`, any sequence of turns
driven by `stopStep` executes at most `cfg.maxSteps` steps. -/
theorem runStopTurns_from_zero_le_maxSteps (cfg : StopConfig)
    (turns : List (Nat × TurnOutcome)) (hPos : cfg.maxSteps > 0) :
    (runStopTurns cfg {} turns).1.steps ≤ cfg.maxSteps :=
  runStopTurns_steps_le_maxSteps cfg {} turns hPos (Nat.zero_le _)

/-- Any sequence of more than `cfg.maxSteps - c.steps` turns driven by `stopStep` (with `cfg.maxSteps > 0`)
is guaranteed to return `some reason`. -/
theorem runStopTurns_stops_within_maxSteps (cfg : StopConfig) (c : LoopCounters)
    (turns : List (Nat × TurnOutcome))
    (hPos : cfg.maxSteps > 0) (hLen : turns.length > cfg.maxSteps - c.steps) :
    ∃ reason, (runStopTurns cfg c turns).2 = some reason := by
  unfold runStopTurns
  induction turns generalizing c with
  | nil =>
    simp at hLen
  | cons t ts ih =>
    simp only [List.foldl, foldStopTurn]
    cases hCheck : (stopStep cfg c (.beforeTurn t.1)).2 with
    | some reason =>
      have hEq : stopStep cfg c (.beforeTurn t.1) = ((stopStep cfg c (.beforeTurn t.1)).1, some reason) := by
        cases hPair : stopStep cfg c (.beforeTurn t.1) with
        | mk c1 r1 =>
          rw [hPair] at hCheck
          simp at hCheck
          subst hCheck
          rfl
      rw [hEq]
      dsimp only
      rw [foldl_foldStopTurn_preserves_stopped]
      exact ⟨reason, rfl⟩
    | none =>
      have hLt : c.steps < cfg.maxSteps := by
        cases Nat.lt_or_ge c.steps cfg.maxSteps with
        | inl h => exact h
        | inr hGe =>
          have hFire := (stopStep_beforeTurn_maxSteps cfg c t.1 hPos hGe).2
          rw [hFire] at hCheck
          cases hCheck
      have hEq : stopStep cfg c (.beforeTurn t.1) = ((stopStep cfg c (.beforeTurn t.1)).1, none) := by
        cases hPair : stopStep cfg c (.beforeTurn t.1) with
        | mk c1 r1 =>
          rw [hPair] at hCheck
          simp at hCheck
          subst hCheck
          rfl
      rw [hEq]
      dsimp only
      have hAfter : stopStep cfg (stopStep cfg c (.beforeTurn t.1)).1 (.afterTurn t.2) =
          ((stopStep cfg (stopStep cfg c (.beforeTurn t.1)).1 (.afterTurn t.2)).1, none) := rfl
      rw [hAfter]
      apply ih
      simp only [List.length_cons] at hLen
      change ts.length > cfg.maxSteps - (c.steps + 1)
      omega

end LeanAgentProofs
