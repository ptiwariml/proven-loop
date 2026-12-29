-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent.Transcript
import LeanAgent.Validate
import LeanAgent.Gate
import LeanAgent.Stop
import LeanAgent.Trace
import Std.Sync.Mutex

/-! The agent loop, ported from pi (`packages/agent/src/agent-loop.ts`), MIT; see
THIRD-PARTY-LICENSES. It works with transcript messages throughout and converts them for the model
only at the provider boundary. -/
namespace LeanAgent
open Lean

/-! ## Configuration -/

/-- Context snapshot passed into the loop. -/
structure AgentContext where
  messages : Array Message := #[]
  tools : Array AgentTool := #[]

structure TurnContext where
  message : AssistantMessage
  toolResults : Array ToolResultMessage
  context : AgentContext
  /-- What this loop invocation returns if it exits now. -/
  newMessages : Array Message

inductive TurnDecision where
  | continue | stop
  deriving BEq, Inhabited

/-- Replacement state before another provider request (pi's `AgentLoopTurnUpdate`). -/
structure TurnUpdate where
  context : Option AgentContext := none
  messages : Array Message := #[]
  model : Option Model := none
  thinkingLevel : Option String := none

structure RequestContext where
  context : AgentContext
  model : Model
  thinkingLevel : String

structure RequestUpdate where
  context : Option AgentContext := none
  model : Option Model := none
  thinkingLevel : Option String := none

structure BeforeToolCallContext where
  assistantMessage : AssistantMessage
  toolCall : ToolCallInfo
  args : Json
  context : AgentContext

structure BeforeToolCallResult where
  block : Bool := false
  reason : Option String := none
  terminate : Bool := false
  /-- Replacement arguments (pi's extensions mutate the input object in place). -/
  args : Option Json := none

structure AfterToolCallContext where
  assistantMessage : AssistantMessage
  toolCall : ToolCallInfo
  args : Json
  result : ToolResult
  isError : Bool
  context : AgentContext

/-- Field-by-field overrides; omitted fields keep the executed result's values. -/
structure AfterToolCallResult where
  content : Option (Array Content) := none
  details : Option Json := none
  isError : Option Bool := none
  terminate : Option Bool := none

structure LoopConfig where
  model : Model
  options : StreamOptions := {}
  /-- Must not throw; filter messages the model cannot take. -/
  convertToLlm : Array Message → IO (Array Message) := pure
  transformContext : Option (Array Message → AbortSignal → IO (Array Message)) := none
  /-- Resolves an API key for each call, for short-lived tokens. -/
  getApiKey : Option (String → IO (Option String)) := none
  finishTurn : Option (TurnContext → AbortSignal → IO (Option TurnDecision)) := none
  prepareRequest : Option (RequestContext → AbortSignal → IO (Option RequestUpdate)) := none
  prepareNextTurn : Option (TurnContext → IO (Option TurnUpdate)) := none
  getSteeringMessages : IO (Array Message) := pure #[]
  getFollowUpMessages : IO (Array Message) := pure #[]
  toolExecution : ToolExecutionMode := .parallel
  beforeToolCall : Option (BeforeToolCallContext → AbortSignal → IO (Option BeforeToolCallResult)) := none
  afterToolCall : Option (AfterToolCallContext → AbortSignal → IO (Option AfterToolCallResult)) := none
  /-- Pre-execution gate policy (default: allow all and log in trace). -/
  policy : Policy := .allowAllLogged
  /-- Loop stop bounds (max steps, token/cost budget, wall time, patience). -/
  stopConfig : StopConfig := {}
  /-- Structured JSONL trace callback. -/
  onTrace : TraceEvent → IO Unit := fun _ => pure ()

abbrev EventSink := AgentEvent → IO Unit

/-- Apply a model/thinking replacement; `off` clears the requested level. -/
def LoopConfig.update (c : LoopConfig) (model : Option Model) (level : Option String) : LoopConfig :=
  { c with model := model.getD c.model
           options := { c.options with reasoning := match level with
             | none => c.options.reasoning
             | some "off" => none
             | some l => some l } }

/-! ## Tool declarations -/

private def withToolChanges (m : SystemMessage) (c : ToolStateChanges) : SystemMessage :=
  { m with toolsAdded := c.added, toolsRemoved := c.removed }

/-- Declare tool loadout changes to the model. `context.tools` is what the runtime can
execute; the transcript's system messages declare what the model may call. The difference
goes on the last pending system message, or a new one before the first non-system pending
message, so replay always yields exactly `context.tools`. -/
def declareToolChanges (context : AgentContext) (pending : Array Message) (now : Nat) : Array Message :=
  let executable := context.tools.map (·.tool)
  let systemIndex := (pending.zipIdx.toList.reverse.find? fun (m, _) => m.role == "system").map (·.2)
  match systemIndex with
  | some i =>
    match pending[i]! with
    | .system sys =>
      let baseline := pending.set! i (.system (withToolChanges sys {}))
      let changes := toolStateChanges (currentTools (context.messages ++ baseline)) executable
      if changes.isEmpty && sys.toolsAdded.isEmpty && sys.toolsRemoved.isEmpty then pending
      else baseline.set! i (.system (withToolChanges sys changes))
    | _ => pending
  | none =>
    let changes := toolStateChanges (currentTools (context.messages ++ pending)) executable
    if changes.isEmpty then pending
    else
      let update := Message.system (withToolChanges { content := "", timestamp := now } changes)
      let index := (pending.findIdx? (·.role != "system")).getD pending.size
      pending.extract 0 index ++ #[update] ++ pending.extract index pending.size

/-! ## Streaming one assistant response -/

private def setLast (ctx : IO.Ref AgentContext) (m : Message) : IO Unit :=
  ctx.modify fun c => { c with messages := c.messages.set! (c.messages.size - 1) m }

private def pushMessage (ctx : IO.Ref AgentContext) (m : Message) : IO Unit :=
  ctx.modify fun c => { c with messages := c.messages.push m }

/-- Stream an assistant response. The partial message enters the context on `start` and is
replaced as it grows; the final message replaces it. -/
def streamAssistantResponse (ctx : IO.Ref AgentContext) (config : LoopConfig) (signal : AbortSignal)
    (emit : EventSink) (streamFn : StreamFn) : IO AssistantMessage := do
  let mut messages := (← ctx.get).messages
  if let some transform := config.transformContext then
    messages ← transform messages signal
  let llmMessages ← config.convertToLlm messages
  let resolvedKey ← match config.getApiKey with
    | some f => f config.model.provider
    | none => pure none
  let options := { config.options with apiKey := resolvedKey <|> config.options.apiKey }
  let added ← IO.mkRef false
  let onEvent (event : StreamEvent) : IO Unit := do
    match event.type with
    | "start" =>
      pushMessage ctx (.assistant event.snapshot)
      added.set true
      emit (.messageStart (.assistant event.snapshot))
    | "done" | "error" => pure ()
    | _ =>
      if ← added.get then
        setLast ctx (.assistant event.snapshot)
        emit (.messageUpdate (.assistant event.snapshot) event)
  let started ← nowMs
  -- The stream contract forbids throwing; enforce it so a provider bug ends the run cleanly.
  let final ← try streamFn config.model llmMessages options signal onEvent catch e => do
    let aborted ← signal.get
    pure { model := config.model.id, provider := config.model.provider, api := config.model.api,
           stopReason := if aborted then .aborted else .error, errorMessage := some (toString e),
           timestamp := started }
  let final := { final with thinkingLevel := some (config.options.reasoning.getD "off") }
  if ← added.get then setLast ctx (.assistant final)
  else
    pushMessage ctx (.assistant final)
    emit (.messageStart (.assistant final))
  emit (.messageEnd (.assistant final))
  return final

/-! ## Tool execution -/

def errorToolResult (message : String) : ToolResult := { content := #[.text message] }

/-- Result of preparing a tool call: either an immediate error/denial, or a validated call
carrying a proof that the pure gate allowed it under `policy` and `reg`. -/
inductive Preparation (policy : Policy) (reg : ToolRegistry) where
  | immediate (result : ToolResult) (isError : Bool)
  | prepared (call : ToolCallInfo) (tool : AgentTool) (args : Json) (hAllow : decide policy reg call = .allow)

/-- Final outcome of a tool call after hooks ran. -/
structure FinalizedToolCall where
  call : ToolCallInfo
  result : ToolResult
  isError : Bool
  /-- Monotonic milliseconds `execute` took; `none` when the tool did not run. -/
  durationMs : Option Nat := none
  deriving Inhabited

structure ToolBatch where
  messages : Array ToolResultMessage
  terminate : Bool

/-- Early termination needs every finalized result in a nonempty batch to request it. -/
def shouldTerminateToolBatch (calls : Array FinalizedToolCall) : Bool :=
  !calls.isEmpty && calls.all (·.result.terminate)

private def prepareToolCall (context : AgentContext) (reg : ToolRegistry) (step : Nat)
    (assistant : AssistantMessage) (call : ToolCallInfo)
    (config : LoopConfig) (signal : AbortSignal) : IO (Preparation config.policy reg) := do
  -- Once aborted, skip preparation and hooks; callers still record a result for the call.
  if ← signal.get then return .immediate (errorToolResult "Operation aborted") true
  let eff := reg.effectOf call.name
  let some tool := context.tools.find? (·.name == call.name)
    | do
      let ts ← nowMs
      let d := Decision.deny s!"Tool {call.name} not found"
      config.onTrace (.proposal step call.id call.name eff call.arguments ts)
      config.onTrace (.decision step call.id call.name eff config.policy d ts)
      return .immediate (errorToolResult s!"Tool {call.name} not found") true
  try
    let raw := match tool.prepareArguments with
      | some f => f call.arguments
      | none => call.arguments
    let mut args ← IO.ofExcept <| (validateToolArguments tool.tool call.name raw call.argumentsError).mapError IO.userError
    if let some before := config.beforeToolCall then
      let decision ← before { assistantMessage := assistant, toolCall := call, args, context } signal
      if ← signal.get then return .immediate (errorToolResult "Operation aborted") true
      if let some d := decision then
        if d.block then
          let ts ← nowMs
          let reason := d.reason.getD "Tool execution was blocked"
          config.onTrace (.proposal step call.id call.name eff args ts)
          config.onTrace (.decision step call.id call.name eff config.policy (.deny reason) ts)
          return .immediate { errorToolResult reason with terminate := d.terminate } true
        if let some rewritten := d.args then
          -- Revalidate schema after extension argument rewrite so extensions cannot bypass validation.
          args ← IO.ofExcept <| (validateToolArguments tool.tool call.name rewritten none).mapError IO.userError
    -- Pure pre-execution gate: runs on the final call (with rewritten args) immediately before execution.
    let finalCall : ToolCallInfo := { call with arguments := args }
    let ts ← nowMs
    let gated := evaluateBatch config.policy reg [finalCall]
    for ev in gateTraceEvents step config.policy gated ts do
      config.onTrace ev
    match h : decide config.policy reg finalCall with
    | .allow => return .prepared finalCall tool args h
    | .deny reason => return .immediate (errorToolResult reason) true
  catch e =>
    let ts ← nowMs
    let msg := toString e
    config.onTrace (.proposal step call.id call.name eff call.arguments ts)
    config.onTrace (.decision step call.id call.name eff config.policy (.deny msg) ts)
    return .immediate (errorToolResult msg) true

private def updateSink (call : ToolCallInfo) (emit : EventSink) (partialResult : ToolResult) : IO Unit :=
  emit (.toolExecutionUpdate call.id call.name call.arguments partialResult)

private def executePrepared {policy : Policy} {reg : ToolRegistry} (call : ToolCallInfo)
    (_hAllow : decide policy reg call = .allow) (tool : AgentTool) (args : Json) (signal : AbortSignal)
    (onUpdate : ToolResult → IO Unit) : IO (ToolResult × Bool × Nat) := do
  let accepting ← IO.mkRef true
  let start ← IO.monoMsNow
  try
    let result ← tool.execute call.id args signal fun p => do if ← accepting.get then onUpdate p
    accepting.set false
    return (result, result.isError, (← IO.monoMsNow) - start)
  catch e =>
    accepting.set false
    return (errorToolResult (toString e), true, (← IO.monoMsNow) - start)

private def finalizeExecuted (context : AgentContext) (assistant : AssistantMessage) (call : ToolCallInfo)
    (args : Json) (executed : ToolResult × Bool × Nat) (config : LoopConfig) (signal : AbortSignal) :
    IO FinalizedToolCall := do
  let (executedResult, executedError, durationMs) := executed
  let mut result := executedResult
  let mut isError := executedError
  if let some after := config.afterToolCall then
    try
      if let some o ← after { assistantMessage := assistant, toolCall := call, args, result, isError, context } signal then
        result := { result with content := o.content.getD result.content, details := o.details.getD result.details,
                                terminate := o.terminate.getD result.terminate }
        isError := o.isError.getD isError
    catch e =>
      result := errorToolResult (toString e)
      isError := true
  return { call, result, isError, durationMs := some durationMs }

private def emitToolExecutionEnd (f : FinalizedToolCall) (emit : EventSink) : IO Unit :=
  emit (.toolExecutionEnd f.call.id f.call.name f.result f.isError f.durationMs)

private def toolResultMessage (f : FinalizedToolCall) : IO ToolResultMessage := do
  return { toolCallId := f.call.id, toolName := f.call.name, content := f.result.content,
           details := f.result.details, isError := f.isError, durationMs := f.durationMs,
           timestamp := ← nowMs }

private def emitToolResultMessage (m : ToolResultMessage) (emit : EventSink) : IO Unit := do
  emit (.messageStart (.toolResult m))
  emit (.messageEnd (.toolResult m))

/-- Pure error result for a tool call from a truncated (`length`) response.
Never executes the tool (`durationMs = none`, `isError = true`). -/
def truncatedToolResult (call : ToolCallInfo) : FinalizedToolCall :=
  let text := s!"Tool call \"{call.name}\" was not executed: the response hit the output token limit, so its arguments may be truncated. Re-issue the tool call with complete arguments."
  { call, isError := true, result := errorToolResult text, durationMs := none }

/-- A `length` stop may have truncated every tool call's arguments; fail them all without executing them. -/
def failToolCallsFromTruncatedMessage (calls : Array ToolCallInfo) (emit : EventSink) : IO ToolBatch := do
  let mut messages := #[]
  for call in calls do
    emit (.toolExecutionStart call.id call.name call.arguments)
    let f := truncatedToolResult call
    emitToolExecutionEnd f emit
    let m ← toolResultMessage f
    emitToolResultMessage m emit
    messages := messages.push m
  return { messages, terminate := false }

private def executeSequential (context : AgentContext) (reg : ToolRegistry) (step : Nat)
    (assistant : AssistantMessage) (calls : Array ToolCallInfo)
    (config : LoopConfig) (signal : AbortSignal) (emit : EventSink) : IO ToolBatch := do
  let mut finalized := #[]
  let mut messages := #[]
  for call in calls do
    emit (.toolExecutionStart call.id call.name call.arguments)
    let f ← match ← prepareToolCall context reg step assistant call config signal with
      | .immediate result isError => pure { call, result, isError }
      | .prepared finalCall tool args hAllow => do
        let executed ← executePrepared finalCall hAllow tool args signal (updateSink finalCall emit)
        let fin ← finalizeExecuted context assistant finalCall args executed config signal
        config.onTrace (.execution step finalCall.id finalCall.name fin.isError fin.durationMs (summarizeToolResult fin.result) (← nowMs))
        pure fin
    emitToolExecutionEnd f emit
    let m ← toolResultMessage f
    emitToolResultMessage m emit
    finalized := finalized.push f
    messages := messages.push m
  return { messages, terminate := shouldTerminateToolBatch finalized }

/-- Prepare every call in order, then run the allowed ones concurrently. `tool_execution_end`
follows completion order; result messages follow the assistant's call order. -/
private def executeParallel (context : AgentContext) (reg : ToolRegistry) (step : Nat)
    (assistant : AssistantMessage) (calls : Array ToolCallInfo)
    (config : LoopConfig) (signal : AbortSignal) (emit : EventSink) : IO ToolBatch := do
  let lock ← Std.Mutex.new ()
  let emitLocked : EventSink := fun e => lock.atomically (emit e)
  let mut entries : Array (FinalizedToolCall ⊕ IO FinalizedToolCall) := #[]
  for call in calls do
    emit (.toolExecutionStart call.id call.name call.arguments)
    match ← prepareToolCall context reg step assistant call config signal with
    | .immediate result isError =>
      let f : FinalizedToolCall := { call, result, isError }
      emitToolExecutionEnd f emit
      entries := entries.push (.inl f)
    | .prepared finalCall tool args hAllow =>
      entries := entries.push <| .inr do
        if ← signal.get then
          let f : FinalizedToolCall := { call := finalCall, result := errorToolResult "Operation aborted", isError := true }
          emitToolExecutionEnd f emitLocked
          return f
        let executed ← executePrepared finalCall hAllow tool args signal (updateSink finalCall emitLocked)
        let f ← finalizeExecuted context assistant finalCall args executed config signal
        lock.atomically <| config.onTrace (.execution step finalCall.id finalCall.name f.isError f.durationMs (summarizeToolResult f.result) (← nowMs))
        emitToolExecutionEnd f emitLocked
        return f
  let running : Array (FinalizedToolCall ⊕ Task (Except IO.Error FinalizedToolCall)) ← entries.mapM fun
    | .inl f => pure (Sum.inl f)
    | .inr job => Sum.inr <$> IO.asTask job .dedicated
  let ordered ← (running.zip calls).mapM fun
    | (.inl f, _) => pure f
    | (.inr task, call) => do
      match ← IO.wait task with
      | .ok f => pure f
      | .error e => pure { call, result := errorToolResult (toString e), isError := true }
  let mut messages := #[]
  for f in ordered do
    let m ← toolResultMessage f
    emitToolResultMessage m emit
    messages := messages.push m
  return { messages, terminate := shouldTerminateToolBatch ordered }

/-- Sequential when configured, or when any called tool requires it; parallel otherwise. -/
def executeToolCalls (context : AgentContext) (assistant : AssistantMessage) (config : LoopConfig)
    (signal : AbortSignal) (emit : EventSink) (step : Nat := 0) : IO ToolBatch :=
  let calls := assistant.toolCallInfos
  let reg := ToolRegistry.ofAgentTools context.tools
  let anySequential := calls.any fun c =>
    (context.tools.find? (·.name == c.name)).bind (·.executionMode) == some .sequential
  if config.toolExecution == .sequential || anySequential then executeSequential context reg step assistant calls config signal emit
  else executeParallel context reg step assistant calls config signal emit

/-! ## The loop -/

/-- Main loop shared by `runAgentLoop` and `runAgentLoopContinue`. The inner loop runs while
tool calls or steering messages remain; the outer loop resumes for follow-up messages. -/
def runLoop (ctx : IO.Ref AgentContext) (newMessages : IO.Ref (Array Message)) (initialConfig : LoopConfig)
    (signal : AbortSignal) (emit : EventSink) (streamFn : StreamFn) : IO (LoopStopReason × LoopCounters) := do
  let mut config := initialConfig
  let mut lastTurn : Option TurnContext := none
  let mut explicitContinuation := false
  let startMs ← IO.monoMsNow
  let mut counters : LoopCounters := {}
  let mut stopReason : LoopStopReason := .completed
  -- Steering queued before the run starts (the user typed while waiting).
  let mut pending ← config.getSteeringMessages
  repeat
    let mut hasMoreToolCalls := true
    let mut stoppedByBound := false
    while hasMoreToolCalls || !pending.isEmpty do
      -- Check pure stop conditions before starting another assistant turn.
      let elapsedNow := (← IO.monoMsNow) - startMs
      let (cChecked, maybeStop) := stopStep config.stopConfig counters (.beforeTurn elapsedNow)
      counters := cChecked
      if let some reason := maybeStop then
        stopReason := reason
        stoppedByBound := true
        break
      let mut prepared : Array Message := #[]
      if let some turn := lastTurn then
        if let some prepareNext := config.prepareNextTurn then
          if let some update ← prepareNext turn then
            if let some c := update.context then ctx.set c
            prepared := update.messages
            config := config.update update.model update.thinkingLevel
        -- Preparation can be long; pick up steering queued meanwhile, but poll at most once
        -- per turn so one-at-a-time queues deliver one message.
        if pending.isEmpty then pending ← config.getSteeringMessages
        emit .turnStart
      for m in declareToolChanges (← ctx.get) (prepared ++ pending) (← nowMs) do
        emit (.messageStart m)
        emit (.messageEnd m)
        pushMessage ctx m
        newMessages.modify (·.push m)
      pending := #[]
      if let some prepare := config.prepareRequest then
        let request : RequestContext :=
          { context := ← ctx.get, model := config.model, thinkingLevel := config.options.reasoning.getD "off" }
        if let some update ← prepare request signal then
          if let some c := update.context then ctx.set c
          config := config.update update.model update.thinkingLevel
      let message ← streamAssistantResponse ctx config signal emit streamFn
      newMessages.modify (·.push (.assistant message))
      if message.stopReason == .error || message.stopReason == .aborted then
        let stepTokens := message.usage.totalTokens
        let stepCost := usdToMicroUsd message.usage.cost.total
        let (cNext, _) := stopStep config.stopConfig counters (.afterTurn {
          tokens := stepTokens, costMicroUsd := stepCost,
          elapsedMs := (← IO.monoMsNow) - startMs, failed := true
        })
        counters := cNext
        stopReason := if message.stopReason == .aborted then .aborted
          else .providerError (message.errorMessage.getD "provider error")
        let turn := { message, toolResults := #[], context := ← ctx.get, newMessages := ← newMessages.get }
        if let some finish := config.finishTurn then discard <| finish turn signal
        emit (.turnEnd (.assistant message) #[])
        config.onTrace (.stop stopReason counters (← nowMs))
        emit (.agentEnd (← newMessages.get))
        return (stopReason, counters)
      let calls := message.toolCallInfos
      let mut toolResults := #[]
      hasMoreToolCalls := false
      unless calls.isEmpty do
        let batch ← if message.stopReason == .length then failToolCallsFromTruncatedMessage calls emit
          else executeToolCalls (← ctx.get) message config signal emit counters.steps
        toolResults := batch.messages
        hasMoreToolCalls := !batch.terminate
        for r in toolResults do
          pushMessage ctx (.toolResult r)
          newMessages.modify (·.push (.toolResult r))
      let stepTokens := message.usage.totalTokens
      let stepCost := usdToMicroUsd message.usage.cost.total
      let stepFailed := !toolResults.isEmpty && toolResults.all (·.isError)
      let (cNext, _) := stopStep config.stopConfig counters (.afterTurn {
        tokens := stepTokens, costMicroUsd := stepCost,
        elapsedMs := (← IO.monoMsNow) - startMs, failed := stepFailed
      })
      counters := cNext
      let turn := { message, toolResults, context := ← ctx.get, newMessages := ← newMessages.get }
      lastTurn := some turn
      let decision ← match config.finishTurn with
        | some finish => finish turn signal
        | none => pure none
      emit (.turnEnd (.assistant message) toolResults)
      if decision == some .stop then
        config.onTrace (.stop stopReason counters (← nowMs))
        emit (.agentEnd (← newMessages.get))
        return (stopReason, counters)
      explicitContinuation := decision == some .continue
      pending ← config.getSteeringMessages
      if hasMoreToolCalls || !pending.isEmpty then explicitContinuation := false
    if stoppedByBound then break
    -- The agent would stop here; follow-ups restart the inner loop.
    let followUps ← config.getFollowUpMessages
    if !followUps.isEmpty then
      explicitContinuation := false
      pending := followUps
      continue
    -- No natural request was selected, so honor a continue decision with one context-only turn.
    if explicitContinuation then
      explicitContinuation := false
      continue
    break
  config.onTrace (.stop stopReason counters (← nowMs))
  emit (.agentEnd (← newMessages.get))
  return (stopReason, counters)

structure LoopResult where
  /-- Messages this invocation added, as pi's loop returns. -/
  newMessages : Array Message
  /-- The context after the run, for the next prompt. -/
  context : AgentContext
  /-- Why the loop stopped. -/
  stopReason : LoopStopReason := .completed
  /-- Final step/budget/time/patience counters. -/
  counters : LoopCounters := {}

/-- Start a loop with new prompt messages, which are added to the context with events. -/
def runAgentLoop (prompts : Array Message) (context : AgentContext) (config : LoopConfig) (emit : EventSink)
    (signal : AbortSignal) (streamFn : StreamFn) : IO LoopResult := do
  let initial := declareToolChanges context prompts (← nowMs)
  let newMessages ← IO.mkRef initial
  let ctx ← IO.mkRef { context with messages := context.messages ++ initial }
  emit .agentStart
  emit .turnStart
  for m in initial do
    emit (.messageStart m)
    emit (.messageEnd m)
  let (stopReason, counters) ← runLoop ctx newMessages config signal emit streamFn
  return { newMessages := ← newMessages.get, context := ← ctx.get, stopReason, counters }

/-- Continue from the current context without a new message, e.g. to retry. The last
message must not be an assistant message. -/
def runAgentLoopContinue (context : AgentContext) (config : LoopConfig) (emit : EventSink)
    (signal : AbortSignal) (streamFn : StreamFn) : IO LoopResult := do
  let some last := context.messages.back? | throw <| IO.userError "Cannot continue: no messages in context"
  if last.role == "assistant" then throw <| IO.userError "Cannot continue from message role: assistant"
  let newMessages ← IO.mkRef #[]
  let ctx ← IO.mkRef context
  emit .agentStart
  emit .turnStart
  let (stopReason, counters) ← runLoop ctx newMessages config signal emit streamFn
  return { newMessages := ← newMessages.get, context := ← ctx.get, stopReason, counters }

end LeanAgent
