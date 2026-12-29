---- MODULE ProvenLoop ----
EXTENDS Naturals

CONSTANTS MaxSteps, Patience

VARIABLES
  phase,
  policy,
  steps,
  streak,
  callEffect,
  decision,
  rewritten,
  pendingDecision,
  stopReason,
  stopCount,
  badWriteExec,
  badUnallowedExec

vars == <<phase, policy, steps, streak, callEffect, decision, rewritten,
          pendingDecision, stopReason, stopCount, badWriteExec, badUnallowedExec>>

Policies == {"allow_all", "read_only"}
Effects == {"none", "read", "write"}
Decisions == {"none", "allow", "deny"}
StopReasons == {
  "none", "completed", "max_steps", "token_budget",
  "cost_budget", "wall_time", "patience", "provider_error", "aborted"
}
Phases == {
  "idle", "stop_check", "wait_model", "gate",
  "rewrite_gate", "execute", "record_turn", "stopped"
}

Init ==
  /\ phase = "idle"
  /\ policy \in Policies
  /\ steps = 0
  /\ streak = 0
  /\ callEffect = "none"
  /\ decision = "none"
  /\ rewritten = FALSE
  /\ pendingDecision = FALSE
  /\ stopReason = "none"
  /\ stopCount = 0
  /\ badWriteExec = FALSE
  /\ badUnallowedExec = FALSE

StartRun ==
  /\ phase = "idle"
  /\ phase' = "stop_check"
  /\ UNCHANGED <<policy, steps, streak, callEffect, decision, rewritten,
                 pendingDecision, stopReason, stopCount, badWriteExec, badUnallowedExec>>

StopCheckPass ==
  /\ phase = "stop_check"
  /\ steps < MaxSteps
  /\ streak < Patience
  /\ phase' = "wait_model"
  /\ UNCHANGED <<policy, steps, streak, callEffect, decision, rewritten,
                 pendingDecision, stopReason, stopCount, badWriteExec, badUnallowedExec>>

StopByMaxSteps ==
  /\ phase = "stop_check"
  /\ steps >= MaxSteps
  /\ phase' = "stopped"
  /\ stopReason' = "max_steps"
  /\ stopCount' = stopCount + 1
  /\ UNCHANGED <<policy, steps, streak, callEffect, decision, rewritten,
                 pendingDecision, badWriteExec, badUnallowedExec>>

StopByPatience ==
  /\ phase = "stop_check"
  /\ steps < MaxSteps
  /\ streak >= Patience
  /\ phase' = "stopped"
  /\ stopReason' = "patience"
  /\ stopCount' = stopCount + 1
  /\ UNCHANGED <<policy, steps, streak, callEffect, decision, rewritten,
                 pendingDecision, badWriteExec, badUnallowedExec>>

StopByBudgetOrTime ==
  /\ phase = "stop_check"
  /\ steps < MaxSteps
  /\ streak < Patience
  /\ phase' = "stopped"
  /\ stopReason' \in {"token_budget", "cost_budget", "wall_time"}
  /\ stopCount' = stopCount + 1
  /\ UNCHANGED <<policy, steps, streak, callEffect, decision, rewritten,
                 pendingDecision, badWriteExec, badUnallowedExec>>

ModelCompletes ==
  /\ phase = "wait_model"
  /\ phase' = "stopped"
  /\ steps' = steps + 1
  /\ streak' = 0
  /\ stopReason' = "completed"
  /\ stopCount' = stopCount + 1
  /\ UNCHANGED <<policy, callEffect, decision, rewritten,
                 pendingDecision, badWriteExec, badUnallowedExec>>

ModelErrorsOrAborts ==
  /\ phase = "wait_model"
  /\ phase' = "stopped"
  /\ steps' = steps + 1
  /\ streak' = IF streak < Patience THEN streak + 1 ELSE streak
  /\ stopReason' \in {"provider_error", "aborted"}
  /\ stopCount' = stopCount + 1
  /\ UNCHANGED <<policy, callEffect, decision, rewritten,
                 pendingDecision, badWriteExec, badUnallowedExec>>

ModelProposesCall ==
  /\ phase = "wait_model"
  /\ phase' = "gate"
  /\ callEffect' \in {"read", "write"}
  /\ rewritten' = FALSE
  /\ pendingDecision' = TRUE
  /\ UNCHANGED <<policy, steps, streak, decision, stopReason, stopCount,
                 badWriteExec, badUnallowedExec>>

ExtensionRewritesCall ==
  /\ phase = "gate"
  /\ ~rewritten
  /\ phase' = "rewrite_gate"
  /\ callEffect' \in {"read", "write"}
  /\ rewritten' = TRUE
  /\ UNCHANGED <<policy, steps, streak, decision, pendingDecision,
                 stopReason, stopCount, badWriteExec, badUnallowedExec>>

GateAllows ==
  /\ phase \in {"gate", "rewrite_gate"}
  /\ ~(policy = "read_only" /\ callEffect = "write")
  /\ phase' = "execute"
  /\ decision' = "allow"
  /\ pendingDecision' = FALSE
  /\ UNCHANGED <<policy, steps, streak, callEffect, rewritten,
                 stopReason, stopCount, badWriteExec, badUnallowedExec>>

GateDenies ==
  /\ phase \in {"gate", "rewrite_gate"}
  /\ policy = "read_only"
  /\ callEffect = "write"
  /\ phase' = "record_turn"
  /\ decision' = "deny"
  /\ pendingDecision' = FALSE
  /\ callEffect' = "none"
  /\ rewritten' = FALSE
  /\ UNCHANGED <<policy, steps, streak, stopReason, stopCount,
                 badWriteExec, badUnallowedExec>>

ExecuteAllowed ==
  /\ phase = "execute"
  /\ decision = "allow"
  /\ phase' = "record_turn"
  /\ badWriteExec' = (badWriteExec \/ (policy = "read_only" /\ callEffect = "write"))
  /\ badUnallowedExec' = (badUnallowedExec \/ (decision # "allow"))
  /\ callEffect' = "none"
  /\ rewritten' = FALSE
  /\ UNCHANGED <<policy, steps, streak, decision, pendingDecision, stopReason, stopCount>>

RecordTurnSuccess ==
  /\ phase = "record_turn"
  /\ decision = "allow"
  /\ phase' = "stop_check"
  /\ steps' = steps + 1
  /\ streak' = 0
  /\ decision' = "none"
  /\ UNCHANGED <<policy, callEffect, rewritten, pendingDecision,
                 stopReason, stopCount, badWriteExec, badUnallowedExec>>

RecordTurnFailure ==
  /\ phase = "record_turn"
  /\ phase' = "stop_check"
  /\ steps' = steps + 1
  /\ streak' = IF streak < Patience THEN streak + 1 ELSE streak
  /\ decision' = "none"
  /\ UNCHANGED <<policy, callEffect, rewritten, pendingDecision,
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
  \/ ModelProposesCall
  \/ ExtensionRewritesCall
  \/ GateAllows
  \/ GateDenies
  \/ ExecuteAllowed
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
  /\ stopReason \in StopReasons
  /\ stopCount \in 0..2
  /\ badWriteExec \in BOOLEAN
  /\ badUnallowedExec \in BOOLEAN

ReadOnlyBlocksWrites ==
  /\ ~badWriteExec
  /\ (phase = "execute" => ~(policy = "read_only" /\ callEffect = "write"))

ExecutedWasAllowed ==
  /\ ~badUnallowedExec
  /\ (phase = "execute" => decision = "allow")

EveryProposalHasDecision ==
  (phase \in {"execute", "record_turn", "stop_check", "stopped"}) => ~pendingDecision

StepsWithinBound ==
  steps <= MaxSteps

SingleStopAtEnd ==
  IF phase = "stopped" THEN stopCount = 1 /\ stopReason # "none"
  ELSE stopCount = 0 /\ stopReason = "none"

====
