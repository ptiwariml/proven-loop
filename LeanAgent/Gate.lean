-- Copyright (c) 2026 Praveen Tiwari
-- SPDX-License-Identifier: LicenseRef-MITNC-1.0

import LeanAgent.Core

/-! Typed tool registry and pure pre-execution gate.

Every tool call passes through `Gate.decide` immediately before execution, including after any
extension rewrites its arguments. Unknown tools default to `Effect.write` (fail-closed under
`Policy.readOnly`). -/
namespace LeanAgent
open Lean

set_option autoImplicit false

/-- Registry entry describing a tool's name, side-effect class, and JSON Schema. -/
structure ToolSpec where
  name : String
  effect : Effect
  parameters : Json := obj []
  deriving Inhabited

/-- Typed tool registry. Lookup defaults to `Effect.write` when a tool name is absent. -/
structure ToolRegistry where
  entries : List ToolSpec := []
  deriving Inhabited

/-- Look up a tool's effect class; unregistered tools fail closed as `Effect.write`. -/
def ToolRegistry.effectOf (reg : ToolRegistry) (toolName : String) : Effect :=
  match reg.entries.find? (fun s => s.name == toolName) with
  | some spec => spec.effect
  | none => .write

/-- Register or override a tool spec in the registry. -/
def ToolRegistry.register (reg : ToolRegistry) (spec : ToolSpec) : ToolRegistry :=
  { entries := spec :: reg.entries }

/-- Build a registry from active runtime `AgentTool` values. -/
def ToolRegistry.ofAgentTools (tools : Array AgentTool) : ToolRegistry :=
  { entries := tools.toList.map fun t =>
      { name := t.tool.name, effect := t.effect, parameters := t.tool.parameters } }

/-- Default registry covering all built-in tools. Raw shell (`bash`) and file mutations are `write`. -/
def defaultRegistry : ToolRegistry :=
  { entries := [
      { name := "read",  effect := .read },
      { name := "ls",    effect := .read },
      { name := "find",  effect := .read },
      { name := "grep",  effect := .read },
      { name := "calc",  effect := .read },
      { name := "bash",  effect := .write },
      { name := "write", effect := .write },
      { name := "edit",  effect := .write }
    ] }

/-- Pluggable gate policy. -/
inductive Policy where
  /-- Allow all tool calls and record every proposal and decision in the trace (default). -/
  | allowAllLogged
  /-- Allow only `Effect.read` tools; deny all `Effect.write` and unregistered tools. -/
  | readOnly
  /-- Allow only tools whose names appear in `allowedTools`. -/
  | allowlist (allowedTools : List String)
  deriving BEq, DecidableEq, Repr, Inhabited

def Policy.toString : Policy → String
  | .allowAllLogged => "allow-all-logged"
  | .readOnly => "read-only"
  | .allowlist ts => "allowlist:" ++ ",".intercalate ts

instance : ToString Policy := ⟨Policy.toString⟩
instance : ToJson Policy := ⟨fun p => toJson p.toString⟩

/-- Parse a CLI or settings policy string. -/
def Policy.parse? (s : String) : Option Policy :=
  let t := s.trimAscii.toString.toLower
  if t == "allow-all" || t == "allow-all-logged" || t == "default" then
    some .allowAllLogged
  else if t == "read-only" || t == "readonly" then
    some .readOnly
  else if t.startsWith "allowlist:" then
    let raw := (t.drop 10).toString
    let names := (raw.splitOn ",").map (·.trimAscii.toString) |>.filter (!·.isEmpty)
    some (.allowlist names)
  else
    none

/-- Outcome of the pure gate for a single tool call. -/
inductive Decision where
  | allow
  | deny (reason : String)
  deriving BEq, DecidableEq, Repr, Inhabited

def Decision.isAllow : Decision → Bool
  | .allow => true
  | .deny _ => false

def Decision.reason? : Decision → Option String
  | .allow => none
  | .deny r => some r

def Decision.kind : Decision → String
  | .allow => "allow"
  | .deny _ => "deny"

instance : ToJson Decision where
  toJson
    | .allow => obj [("kind", toJson "allow")]
    | .deny r => obj [("kind", toJson "deny"), ("reason", toJson r)]

/-- Pure pre-execution gate function. Every tool call is checked here before execution. -/
def decide (policy : Policy) (reg : ToolRegistry) (call : ToolCallInfo) : Decision :=
  let eff := reg.effectOf call.name
  match policy with
  | .allowAllLogged => .allow
  | .readOnly =>
    match eff with
    | .read => .allow
    | .write => .deny s!"Policy read-only denies write tool \"{call.name}\""
  | .allowlist allowed =>
    if allowed.contains call.name then .allow
    else .deny s!"Policy allowlist denies tool \"{call.name}\""

/-- A proposed tool call paired with its classified effect and gate decision. -/
structure GatedCall where
  call : ToolCallInfo
  effect : Effect
  decision : Decision
  deriving Inhabited

/-- Evaluate a batch of proposed tool calls through the pure gate. -/
def evaluateBatch (policy : Policy) (reg : ToolRegistry) (calls : List ToolCallInfo) : List GatedCall :=
  calls.map fun call =>
    { call, effect := reg.effectOf call.name, decision := decide policy reg call }

/-- Filter a gated batch down to the calls that are permitted to execute. -/
def executableCalls (gated : List GatedCall) : List GatedCall :=
  gated.filter (fun g => g.decision.isAllow)

end LeanAgent
