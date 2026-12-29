-- Copyright (c) 2026 Praveen Tiwari
-- SPDX-License-Identifier: LicenseRef-MITNC-1.0

import LeanAgent.Gate
import LeanAgent.Stop
import Std.Sync.Mutex

/-! JSONL trace events, secret redaction, and trace invariant checker. -/
namespace LeanAgent
open Lean

set_option autoImplicit false

/-- One structured event in the JSONL agent trace. -/
inductive TraceEvent where
  | proposal (step : Nat) (toolCallId toolName : String) (effect : Effect) (args : Json) (timestamp : Nat)
  | decision (step : Nat) (toolCallId toolName : String) (effect : Effect) (policy : Policy) (decision : Decision) (timestamp : Nat)
  | execution (step : Nat) (toolCallId toolName : String) (isError : Bool) (durationMs : Option Nat) (summary : String) (timestamp : Nat)
  | stop (reason : LoopStopReason) (counters : LoopCounters) (timestamp : Nat)
  deriving Inhabited

def TraceEvent.kind : TraceEvent → String
  | .proposal .. => "proposal"
  | .decision .. => "decision"
  | .execution .. => "execution"
  | .stop .. => "stop"

instance : ToJson TraceEvent where
  toJson
    | .proposal step id name eff args ts => obj [
        ("type", toJson "proposal"),
        ("step", toJson step),
        ("toolCallId", toJson id),
        ("toolName", toJson name),
        ("effect", toJson eff),
        ("args", args),
        ("timestamp", toJson ts)
      ]
    | .decision step id name eff pol dec ts => obj [
        ("type", toJson "decision"),
        ("step", toJson step),
        ("toolCallId", toJson id),
        ("toolName", toJson name),
        ("effect", toJson eff),
        ("policy", toJson pol),
        ("decision", toJson dec.kind),
        ("reason", match dec.reason? with | some r => toJson r | none => .null),
        ("timestamp", toJson ts)
      ]
    | .execution step id name isErr dur summary ts => obj [
        ("type", toJson "execution"),
        ("step", toJson step),
        ("toolCallId", toJson id),
        ("toolName", toJson name),
        ("isError", toJson isErr),
        ("durationMs", match dur with | some d => toJson d | none => .null),
        ("summary", toJson summary),
        ("timestamp", toJson ts)
      ]
    | .stop reason counters ts => obj [
        ("type", toJson "stop"),
        ("reason", toJson reason),
        ("counters", toJson counters),
        ("timestamp", toJson ts)
      ]

/-- Pure trace events emitted for a gated batch: one proposal followed by one decision per call. -/
def gateTraceEvents (step : Nat) (policy : Policy) (gated : List GatedCall) (ts : Nat) : List TraceEvent :=
  gated.flatMap fun g => [
    .proposal step g.call.id g.call.name g.effect g.call.arguments ts,
    .decision step g.call.id g.call.name g.effect policy g.decision ts
  ]

/-- Summarize a tool result to a bounded plain-text snippet for trace logging. -/
def summarizeToolResult (r : ToolResult) (maxChars : Nat := 240) : String :=
  let txt := (contentText r.content).replace "\n" " " |>.trimAscii.toString
  if txt.length <= maxChars then txt
  else (txt.take maxChars).toString ++ "..."

/-- Replace every occurrence of `needle` in `s` with `replacement`. -/
def replaceSecret (s needle replacement : String) : String :=
  if needle.isEmpty then s else s.replace needle replacement

private def isTokenChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '-' || c == '.'

/-- Mask common API-key prefixes (e.g. `xai-`, `sk-`, `ghp_`, `gho_`, `github_pat_`) followed by token chars. -/
def maskTokenPrefix (s pfx : String) : String :=
  if pfx.isEmpty then s
  else match s.splitOn pfx with
  | [] => s
  | first :: rest =>
    let masked := rest.map fun chunk =>
      let chars := chunk.toList
      let tokLen := (chars.takeWhile isTokenChar).length
      if tokLen >= 8 then "[REDACTED]" ++ String.ofList (chars.drop tokLen)
      else pfx ++ chunk
    first ++ String.join masked

/-- Redact known secret values and common API token patterns from a serialized trace line. -/
def redactSecrets (s : String) (secrets : List String := []) : String :=
  let step1 := secrets.foldl (fun acc sec =>
    if sec.length >= 6 then replaceSecret acc sec "[REDACTED]" else acc) s
  let prefixes := ["xai-", "sk-ant-", "sk-proj-", "sk-", "ghp_", "gho_", "github_pat_", "AIzaSy"]
  prefixes.foldl maskTokenPrefix step1

/-- Environment variable names whose values are always scrubbed from traces. -/
def secretEnvVarNames : List String := [
  "XAI_API_KEY", "ANTHROPIC_API_KEY", "OPENAI_API_KEY", "GEMINI_API_KEY",
  "GROQ_API_KEY", "OPENROUTER_API_KEY", "GH_TOKEN", "GITHUB_TOKEN",
  "AWS_SECRET_ACCESS_KEY", "AWS_SESSION_TOKEN"
]

/-- Collect non-empty secret values currently present in the process environment. -/
def collectEnvSecrets : IO (List String) := do
  let mut out : List String := []
  for name in secretEnvVarNames do
    if let some v ← IO.getEnv name then
      if v.length >= 6 then out := v :: out
  return out

/-- Pure invariant check on a list of `TraceEvent`s:
1. Every `decision` has a preceding `proposal` with the same `toolCallId`.
2. Every `execution` has a preceding `allow` `decision` with the same `toolCallId`.
3. Every `proposal` receives a `decision`.
4. The trace ends with exactly one `stop` event (and no events follow it). -/
def checkTraceEvents (events : List TraceEvent) : Except String Unit := do
  let mut proposed : List String := []
  let mut decided : List String := []
  let mut allowed : List String := []
  let mut stopCount : Nat := 0
  for ev in events do
    if stopCount > 0 then
      throw "Trace has events after stop"
    match ev with
    | .proposal _ id _ _ _ _ =>
      proposed := id :: proposed
    | .decision _ id _ _ _ dec _ =>
      unless proposed.contains id do
        throw s!"Decision for {id} has no preceding proposal"
      decided := id :: decided
      if dec.isAllow then
        allowed := id :: allowed
    | .execution _ id _ _ _ _ _ =>
      unless allowed.contains id do
        throw s!"Execution for {id} has no preceding allow decision"
    | .stop _ _ _ =>
      stopCount := stopCount + 1
  if stopCount != 1 then
    throw s!"Trace must end with exactly one stop event (found {stopCount})"
  for id in proposed do
    unless decided.contains id do
      throw s!"Proposal for {id} has no decision"
  return ()

/-- Summary returned by `checkTraceJsonl`. -/
structure TraceSummary where
  proposals : Nat := 0
  allows : Nat := 0
  denies : Nat := 0
  executions : Nat := 0
  stopKind : String := ""
  deriving BEq, Repr, Inhabited

/-- Parse and validate a JSONL trace file's contents. -/
def checkTraceJsonl (content : String) : Except String TraceSummary := do
  let lines := (content.splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty)
  if lines.isEmpty then throw "Trace is empty"
  let mut proposed : List String := []
  let mut decided : List String := []
  let mut allowed : List String := []
  let mut stopCount : Nat := 0
  let mut summary : TraceSummary := {}
  let mut lineNo : Nat := 0
  for line in lines do
    lineNo := lineNo + 1
    let j ← match Json.parse line with
      | .ok v => pure v
      | .error e => throw s!"Line {lineNo}: invalid JSON: {e}"
    if stopCount > 0 then
      throw s!"Line {lineNo}: event appears after stop"
    let typ := str j "type"
    match typ with
    | "proposal" =>
      let id := str j "toolCallId"
      if id.isEmpty then throw s!"Line {lineNo}: proposal missing toolCallId"
      proposed := id :: proposed
      summary := { summary with proposals := summary.proposals + 1 }
    | "decision" =>
      let id := str j "toolCallId"
      let dec := str j "decision"
      if id.isEmpty then throw s!"Line {lineNo}: decision missing toolCallId"
      unless proposed.contains id do
        throw s!"Line {lineNo}: decision for {id} has no preceding proposal"
      decided := id :: decided
      if dec == "allow" then
        allowed := id :: allowed
        summary := { summary with allows := summary.allows + 1 }
      else if dec == "deny" then
        summary := { summary with denies := summary.denies + 1 }
      else
        throw s!"Line {lineNo}: invalid decision '{dec}'"
    | "execution" =>
      let id := str j "toolCallId"
      if id.isEmpty then throw s!"Line {lineNo}: execution missing toolCallId"
      unless allowed.contains id do
        throw s!"Line {lineNo}: execution for {id} has no preceding allow decision"
      summary := { summary with executions := summary.executions + 1 }
    | "stop" =>
      stopCount := stopCount + 1
      let reasonKind := match field? j "reason" with
        | some r => str r "kind"
        | none => ""
      if reasonKind.isEmpty then throw s!"Line {lineNo}: stop missing reason.kind"
      summary := { summary with stopKind := reasonKind }
    | other =>
      throw s!"Line {lineNo}: unknown trace event type '{other}'"
  if stopCount != 1 then
    throw s!"Trace must end with exactly one stop event (found {stopCount})"
  for id in proposed do
    unless decided.contains id do
      throw s!"Proposal for {id} has no decision"
  return summary

/-- Create a redacted JSONL trace sink that appends one JSON line per event. -/
def makeTraceWriter (path : String) : IO (TraceEvent → IO Unit) := do
  let secrets ← collectEnvSecrets
  let lock ← Std.Mutex.new ()
  if let some parent := (System.FilePath.mk path).parent then
    IO.FS.createDirAll parent
  -- Start with a fresh file for each run.
  IO.FS.writeFile path ""
  return fun ev => lock.atomically do
    let raw := (toJson ev).compress
    let safe := redactSecrets raw secrets
    let h ← IO.FS.Handle.mk path .append
    h.putStrLn safe
    h.flush

end LeanAgent
