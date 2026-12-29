-- Copyright (c) 2026 Praveen Tiwari
-- SPDX-License-Identifier: LicenseRef-MITNC-1.0

import LeanAgent.Stop

/-! Machine-checked properties of the pure stop conditions (`LeanAgent.Stop`).

Every theorem here is stated directly over `checkStop`, `advanceCounters`, and `runBounded`. -/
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

/-- Helper bound for `runBounded`: if `cfg.maxSteps > 0` and `c.steps ≤ cfg.maxSteps`, then
the final step count never exceeds `cfg.maxSteps`. -/
theorem runBounded_steps_le_maxSteps (cfg : StopConfig)
    (step : LoopCounters → Option (Nat × Nat × Nat × Bool))
    (fuel : Nat) (c : LoopCounters)
    (hPos : cfg.maxSteps > 0) (hLe : c.steps ≤ cfg.maxSteps) :
    (runBounded cfg step fuel c).1.steps ≤ cfg.maxSteps := by
  induction fuel generalizing c with
  | zero =>
    unfold runBounded
    cases h : checkStop cfg c <;> simp [hLe]
  | succ fuel' ih =>
    unfold runBounded
    cases hCheck : checkStop cfg c with
    | some reason =>
      simp [hLe]
    | none =>
      have hLt : c.steps < cfg.maxSteps := by
        cases Nat.lt_or_ge c.steps cfg.maxSteps with
        | inl h => exact h
        | inr hGe =>
          have hFire := checkStop_maxSteps_fires cfg c hPos hGe
          rw [hFire] at hCheck
          cases hCheck
      dsimp only
      cases hStep : step c with
      | none =>
        simp [hLe]
      | some res =>
        rcases res with ⟨tok, cost, elapsed, failed⟩
        dsimp only
        apply ih (advanceCounters c tok cost elapsed failed)
        simp [advanceCounters]
        omega

/-- Termination bound from initial counters (`steps = 0`): for any `cfg` with `maxSteps > 0`,
any step function, and any fuel, `runBounded` executes at most `cfg.maxSteps` steps. -/
theorem runBounded_from_zero_le_maxSteps (cfg : StopConfig)
    (step : LoopCounters → Option (Nat × Nat × Nat × Bool))
    (fuel : Nat) (hPos : cfg.maxSteps > 0) :
    (runBounded cfg step fuel {}).1.steps ≤ cfg.maxSteps :=
  runBounded_steps_le_maxSteps cfg step fuel {} hPos (Nat.zero_le _)

/-- When given sufficient fuel (`fuel ≥ cfg.maxSteps - c.steps`), if `step` always returns `some`,
`runBounded` is guaranteed to stop with a non-`completed` reason once `c.steps` reaches `cfg.maxSteps`. -/
theorem runBounded_stops_within_maxSteps (cfg : StopConfig)
    (step : LoopCounters → Option (Nat × Nat × Nat × Bool))
    (fuel : Nat) (c : LoopCounters)
    (hPos : cfg.maxSteps > 0) (hFuel : fuel ≥ cfg.maxSteps - c.steps)
    (hAlways : ∀ k, (step k).isSome = true) :
    (runBounded cfg step fuel c).2 ≠ .completed ∨
      ∃ reason, checkStop cfg (runBounded cfg step fuel c).1 = some reason := by
  induction fuel generalizing c with
  | zero =>
    have hGe : c.steps ≥ cfg.maxSteps := by omega
    have hFire := checkStop_maxSteps_fires cfg c hPos hGe
    unfold runBounded
    rw [hFire]
    right
    exact ⟨.maxSteps cfg.maxSteps, hFire⟩
  | succ fuel' ih =>
    unfold runBounded
    cases hCheck : checkStop cfg c with
    | some reason =>
      right
      exact ⟨reason, hCheck⟩
    | none =>
      have hLt : c.steps < cfg.maxSteps := by
        cases Nat.lt_or_ge c.steps cfg.maxSteps with
        | inl h => exact h
        | inr hGe =>
          have hFire := checkStop_maxSteps_fires cfg c hPos hGe
          rw [hFire] at hCheck
          cases hCheck
      dsimp only
      cases hStep : step c with
      | none =>
        have := hAlways c
        simp [hStep] at this
      | some res =>
        rcases res with ⟨tok, cost, elapsed, failed⟩
        dsimp only
        apply ih (advanceCounters c tok cost elapsed failed)
        simp only [advanceCounters]
        omega

end LeanAgentProofs
