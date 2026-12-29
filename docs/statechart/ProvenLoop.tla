---------------------------- MODULE ProvenLoop ----------------------------
EXTENDS Naturals

CONSTANTS MaxSteps, Patience, MaxBatch

ASSUME MaxSteps \in Nat /\ MaxSteps >= 1
ASSUME Patience \in Nat /\ Patience >= 1
ASSUME MaxBatch \in Nat /\ MaxBatch >= 2

VARIABLES
  phase,
  policy,
  steps,
  streak,
  callEffect,
  decision,
  rewritten,
  pendingDecision,
  batchRem,
  allowedCount,
  allowedHasWrite,
  stopReason,
  stopCount,
  badWriteExec,
  badUnallowedExec

vars == <<phase, policy, steps, streak, callEffect, decision, rewritten,
          pendingDecision, batchRem, allowedCount, allowedHasWrite,
          stopReason, stopCount, badWriteExec, badUnallowedExec>>

Phases == {
  "init", "stop_check", "model", "fail_truncated", "prepare",
  "gate", "execute_parallel", "record_turn", "stopped"
}

Policies == {"allow_all", "read_only"}
Effects == {"read", "write"}
Decisions == {"none", "allow", "deny"}
StopReasons == {
  "none", "completed", "max_steps", "patience",
  "budget_or_time", "provider_error", "aborted"
}

Init ==
  /\ phase = "init"
  /\ policy \in Policies
  /\ steps = 0
  /\ streak = 0
  /\ callEffect = "read"
  /\ decision = "none"
  /\ rewritten = FALSE
  /\ pendingDecision = FALSE
  /\ batchRem = 0
  /\ allowedCount = 0
  /\ allowedHasWrite = FALSE
  /\ stopReason = "none"
  /\ stopCount = 0
  /\ badWriteExec = FALSE
  /\ badUnallowedExec = FALSE

StartRun ==
  /\ phase = "init"
  /\ phase' = "stop_check"
  /\ UNCHANGED <<policy, steps, streak, callEffect, decision, rewritten,
                 pendingDecision, batchRem, allowedCount, allowedHasWrite,
                 stopReason, stopCount, badWriteExec, badUnallowedExec>>

StopCheckPass ==
  /\ phase = "stop_check"
  /\ steps < MaxSteps
  /\ streak < Patience
  /\ phase' = "model"
  /\ UNCHANGED <<policy, steps, streak, callEffect, decision, rewritten,
                 pendingDecision, batchRem, allowedCount, allowedHasWrite,
                 stopReason, stopCount, badWriteExec, badUnallowedExec>>

StopByMaxSteps ==
  /\ phase = "stop_check"
  /\ steps >= MaxSteps
  /\ phase' = "stopped"
  /\ stopReason' = "max_steps"
  /\ stopCount' = stopCount + 1
  /\ UNCHANGED <<policy, steps, streak, callEffect, decision, rewritten,
                 pendingDecision, batchRem, allowedCount, allowedHasWrite,
                 badWriteExec, badUnallowedExec>>

StopByPatience ==
  /\ phase = "stop_check"
  /\ steps < MaxSteps
  /\ streak >= Patience
  /\ phase' = "stopped"
  /\ stopReason' = "patience"
  /\ stopCount' = stopCount + 1
  /\ UNCHANGED <<policy, steps, streak, callEffect, decision, rewritten,
                 pendingDecision, batchRem, allowedCount, allowedHasWrite,
                 badWriteExec, badUnallowedExec>>

StopByBudgetOrTime ==
  /\ phase = "stop_check"
  /\ steps < MaxSteps
  /\ streak < Patience
  /\ phase' = "stopped"
  /\ stopReason' = "budget_or_time"
  /\ stopCount' = stopCount + 1
  /\ UNCHANGED <<policy, steps, streak, callEffect, decision, rewritten,
                 pendingDecision, batchRem, allowedCount, allowedHasWrite,
                 badWriteExec, badUnallowedExec>>

ModelCompletes ==
  /\ phase = "model"
  /\ phase' = "stopped"
  /\ steps' = steps + 1
  /\ stopReason' = "completed"
  /\ stopCount' = stopCount + 1
  /\ UNCHANGED <<policy, streak, callEffect, decision, rewritten,
                 pendingDecision, batchRem, allowedCount, allowedHasWrite,
                 badWriteExec, badUnallowedExec>>

ModelErrorsOrAborts ==
  /\ phase = "model"
  /\ phase' = "stopped"
  /\ steps' = steps + 1
  /\ stopReason' \in {"provider_error", "aborted"}
  /\ stopCount' = stopCount + 1
  /\ UNCHANGED <<policy, streak, callEffect, decision, rewritten,
                 pendingDecision, batchRem, allowedCount, allowedHasWrite,
                 badWriteExec, badUnallowedExec>>

ModelTruncates ==
  /\ phase = "model"
  /\ phase' = "fail_truncated"
  /\ batchRem' = 0
  /\ allowedCount' = 0
  /\ allowedHasWrite' = FALSE
  /\ pendingDecision' = FALSE
  /\ UNCHANGED <<policy, steps, streak, callEffect, decision, rewritten,
                 stopReason, stopCount, badWriteExec, badUnallowedExec>>

FailTruncatedCalls ==
  /\ phase = "fail_truncated"
  /\ phase' = "record_turn"
  /\ decision' = "deny"
  /\ UNCHANGED <<policy, steps, streak, callEffect, rewritten,
                 pendingDecision, batchRem, allowedCount, allowedHasWrite,
                 stopReason, stopCount, badWriteExec, badUnallowedExec>>

ModelProposesBatch ==
  /\ phase = "model"
  /\ \E n \in 1..MaxBatch :
       /\ batchRem' = n
       /\ phase' = "prepare"
       /\ allowedCount' = 0
       /\ allowedHasWrite' = FALSE
       /\ decision' = "none"
       /\ rewritten' = FALSE
       /\ pendingDecision' = FALSE
  /\ UNCHANGED <<policy, steps, streak, callEffect,
                 stopReason, stopCount, badWriteExec, badUnallowedExec>>

PrepareNextCall ==
  /\ phase = "prepare"
  /\ batchRem > 0
  /\ \E eff \in Effects :
       /\ phase' = "gate"
       /\ callEffect' = eff
       /\ decision' = "none"
       /\ rewritten' = FALSE
       /\ pendingDecision' = TRUE
  /\ UNCHANGED <<policy, steps, streak, batchRem, allowedCount, allowedHasWrite,
                 stopReason, stopCount, badWriteExec, badUnallowedExec>>

ExtensionRewritesCall ==
  /\ phase = "gate"
  /\ ~rewritten
  /\ rewritten' = TRUE
  /\ UNCHANGED <<phase, policy, steps, streak, callEffect, decision,
                 pendingDecision, batchRem, allowedCount, allowedHasWrite,
                 stopReason, stopCount, badWriteExec, badUnallowedExec>>

GateAllows ==
  /\ phase = "gate"
  /\ ~(policy = "read_only" /\ callEffect = "write")
  /\ decision' = "allow"
  /\ pendingDecision' = FALSE
  /\ batchRem' = batchRem - 1
  /\ allowedCount' = allowedCount + 1
  /\ allowedHasWrite' = (allowedHasWrite \/ callEffect = "write")
  /\ phase' = IF batchRem = 1 THEN "execute_parallel" ELSE "prepare"
  /\ UNCHANGED <<policy, steps, streak, callEffect, rewritten,
                 stopReason, stopCount, badWriteExec, badUnallowedExec>>

GateDenies ==
  /\ phase = "gate"
  /\ policy = "read_only" /\ callEffect = "write"
  /\ decision' = "deny"
  /\ pendingDecision' = FALSE
  /\ batchRem' = batchRem - 1
  /\ phase' = IF batchRem = 1
               THEN (IF allowedCount > 0 THEN "execute_parallel" ELSE "record_turn")
               ELSE "prepare"
  /\ UNCHANGED <<policy, steps, streak, callEffect, rewritten,
                 allowedCount, allowedHasWrite,
                 stopReason, stopCount, badWriteExec, badUnallowedExec>>

ExecuteParallelStep ==
  /\ phase = "execute_parallel"
  /\ allowedCount > 0
  /\ badWriteExec' = (badWriteExec \/ (policy = "read_only" /\ allowedHasWrite))
  /\ badUnallowedExec' = (badUnallowedExec \/ (allowedCount = 0))
  /\ allowedCount' = allowedCount - 1
  /\ phase' = IF allowedCount = 1 THEN "record_turn" ELSE "execute_parallel"
  /\ allowedHasWrite' = IF allowedCount = 1 THEN FALSE ELSE allowedHasWrite
  /\ UNCHANGED <<policy, steps, streak, callEffect, decision, rewritten,
                 pendingDecision, batchRem, stopReason, stopCount>>

RecordTurnSuccess ==
  /\ phase = "record_turn"
  /\ phase' = "stop_check"
  /\ steps' = steps + 1
  /\ streak' = 0
  /\ decision' = "none"
  /\ allowedHasWrite' = FALSE
  /\ UNCHANGED <<policy, callEffect, rewritten, pendingDecision,
                 batchRem, allowedCount,
                 stopReason, stopCount, badWriteExec, badUnallowedExec>>

RecordTurnFailure ==
  /\ phase = "record_turn"
  /\ phase' = "stop_check"
  /\ steps' = steps + 1
  /\ streak' = IF streak < Patience THEN streak + 1 ELSE streak
  /\ decision' = "none"
  /\ allowedHasWrite' = FALSE
  /\ UNCHANGED <<policy, callEffect, rewritten, pendingDecision,
                 batchRem, allowedCount,
                 stopReason, stopCount, badWriteExec, badUnallowedExec>>

Done ==
  /\ phase = "stopped"
  /\ UNCHANGED vars

Next ==
  \/ StartRun
  \/ StopCheckPass
  \/ StopByMaxSteps
  \/ StopByPatience
  \/ StopByBudgetOrTime
  \/ ModelCompletes
  \/ ModelErrorsOrAborts
  \/ ModelTruncates
  \/ FailTruncatedCalls
  \/ ModelProposesBatch
  \/ PrepareNextCall
  \/ ExtensionRewritesCall
  \/ GateAllows
  \/ GateDenies
  \/ ExecuteParallelStep
  \/ RecordTurnSuccess
  \/ RecordTurnFailure
  \/ Done

TypeOK ==
  /\ phase \in Phases
  /\ policy \in Policies
  /\ steps \in 0..MaxSteps
  /\ streak \in 0..Patience
  /\ callEffect \in Effects
  /\ decision \in Decisions
  /\ rewritten \in BOOLEAN
  /\ pendingDecision \in BOOLEAN
  /\ batchRem \in 0..MaxBatch
  /\ allowedCount \in 0..MaxBatch
  /\ allowedHasWrite \in BOOLEAN
  /\ stopReason \in StopReasons
  /\ stopCount \in 0..2
  /\ badWriteExec \in BOOLEAN
  /\ badUnallowedExec \in BOOLEAN

ReadOnlyBlocksWrites ==
  /\ ~badWriteExec
  /\ (phase = "execute_parallel" => ~(policy = "read_only" /\ allowedHasWrite))

ExecutedWasAllowed ==
  /\ ~badUnallowedExec
  /\ (phase = "execute_parallel" => allowedCount > 0)

EveryProposalHasDecision ==
  (phase \in {"execute_parallel", "fail_truncated", "record_turn", "stop_check", "stopped"}) => ~pendingDecision

TruncatedNeverExecutes ==
  (phase = "fail_truncated") => (allowedCount = 0 /\ ~allowedHasWrite /\ ~pendingDecision)

StepsWithinBound ==
  steps <= MaxSteps

SingleStopAtEnd ==
  IF phase = "stopped" THEN stopCount = 1 /\ stopReason # "none"
  ELSE stopCount = 0 /\ stopReason = "none"

====
