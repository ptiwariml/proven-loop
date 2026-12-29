-- Copyright (c) 2026 Praveen Tiwari
-- SPDX-License-Identifier: LicenseRef-MITNC-1.0

import LeanAgent.Gate
import LeanAgent.Trace
import LeanAgent.Loop
import LeanAgent.Tools
import LeanAgent.SearchTools
import LeanAgent.CalcTool

/-! Machine-checked properties of the pure pre-execution gate (`LeanAgent.Gate`) and
batch trace generation (`LeanAgent.Trace`).

Every theorem here is stated directly over the shipped functions `LeanAgent.decide`,
`evaluateBatch`, `executableCalls`, and `gateTraceEvents` that `LeanAgent.Loop` calls at runtime. -/
namespace LeanAgentProofs
open LeanAgent

set_option autoImplicit false

/-! ## Gate soundness -/

/-- Under `Policy.readOnly`, no call whose registry effect is `Effect.write` is allowed. -/
theorem decide_readOnly_denies_write (reg : ToolRegistry) (call : ToolCallInfo)
    (h : reg.effectOf call.name = .write) :
    (LeanAgent.decide .readOnly reg call).isAllow = false := by
  simp [LeanAgent.decide, h, Decision.isAllow]

/-- Under `Policy.readOnly`, any call whose registry effect is `Effect.read` is allowed. -/
theorem decide_readOnly_allows_read (reg : ToolRegistry) (call : ToolCallInfo)
    (h : reg.effectOf call.name = .read) :
    LeanAgent.decide .readOnly reg call = .allow := by
  simp [LeanAgent.decide, h]

/-- Under `Policy.allowAllLogged`, every call is allowed (and logged in the trace). -/
theorem decide_allowAllLogged (reg : ToolRegistry) (call : ToolCallInfo) :
    LeanAgent.decide .allowAllLogged reg call = .allow := by
  simp [LeanAgent.decide]

/-- Under `Policy.allowlist`, a call is allowed if and only if its name is in the allowlist. -/
theorem decide_allowlist_iff (allowed : List String) (reg : ToolRegistry) (call : ToolCallInfo) :
    (LeanAgent.decide (.allowlist allowed) reg call).isAllow = true ↔ allowed.contains call.name = true := by
  by_cases h : call.name ∈ allowed <;> simp [LeanAgent.decide, h, Decision.isAllow]

/-- Fail-closed registry lookup: any tool name not present in `reg.entries` has `Effect.write`. -/
theorem effectOf_unknown_is_write (reg : ToolRegistry) (name : String)
    (h : ∀ s ∈ reg.entries, s.name ≠ name) :
    reg.effectOf name = .write := by
  unfold ToolRegistry.effectOf
  have hNone : reg.entries.find? (fun s => s.name == name) = none := by
    rw [List.find?_eq_none]
    intro s hs
    simp [h s hs]
  rw [hNone]

/-- Built-in mutating tools (`bash`, `write`, `edit`) are classified as `Effect.write`. -/
theorem defaultRegistry_write_tools :
    defaultRegistry.effectOf "bash" = .write ∧
    defaultRegistry.effectOf "write" = .write ∧
    defaultRegistry.effectOf "edit" = .write := by
  decide

/-- Built-in read-only tools (`read`, `ls`, `find`, `grep`, `calc`) are classified as `Effect.read`. -/
theorem defaultRegistry_read_tools :
    defaultRegistry.effectOf "read" = .read ∧
    defaultRegistry.effectOf "ls" = .read ∧
    defaultRegistry.effectOf "find" = .read ∧
    defaultRegistry.effectOf "grep" = .read ∧
    defaultRegistry.effectOf "calc" = .read := by
  decide

/-- Non-vacuity witness: `bash` under `defaultRegistry` is denied by `Policy.readOnly`. -/
theorem readOnly_denies_bash_witness :
    ∃ call : ToolCallInfo,
      defaultRegistry.effectOf call.name = .write ∧
      (LeanAgent.decide .readOnly defaultRegistry call).isAllow = false := by
  let bashCall : ToolCallInfo := { id := "c1", name := "bash", arguments := .null }
  refine ⟨bashCall, by decide, ?_⟩
  exact decide_readOnly_denies_write defaultRegistry bashCall (by decide)

/-! ## Execution filtering and trace completeness -/

/-- Every call returned by `executableCalls (evaluateBatch policy reg calls)` has an `allow` decision. -/
theorem executableCalls_only_allowed (policy : Policy) (reg : ToolRegistry)
    (calls : List ToolCallInfo) (g : GatedCall)
    (hg : g ∈ executableCalls (evaluateBatch policy reg calls)) :
    g.decision = .allow ∧ LeanAgent.decide policy reg g.call = .allow := by
  simp only [executableCalls, evaluateBatch, List.mem_filter, List.mem_map] at hg
  rcases hg with ⟨⟨call, _, rfl⟩, hAllow⟩
  cases hDec : LeanAgent.decide policy reg call with
  | allow => exact ⟨rfl, rfl⟩
  | deny r => simp [hDec, Decision.isAllow] at hAllow

/-- Under `Policy.readOnly`, every call in `executableCalls (evaluateBatch .readOnly reg calls)`
has `Effect.read` (no `write` call can execute). -/
theorem executableCalls_readOnly_no_write (reg : ToolRegistry)
    (calls : List ToolCallInfo) (g : GatedCall)
    (hg : g ∈ executableCalls (evaluateBatch .readOnly reg calls)) :
    reg.effectOf g.call.name = .read := by
  have hAllow := (executableCalls_only_allowed .readOnly reg calls g hg).2
  cases hEff : reg.effectOf g.call.name with
  | read => rfl
  | write =>
    have hDeny := decide_readOnly_denies_write reg g.call hEff
    simp [hAllow, Decision.isAllow] at hDeny

/-- `gateTraceEvents` emits exactly two events (proposal + decision) per proposed call. -/
theorem gateTraceEvents_length (step : Nat) (policy : Policy) (reg : ToolRegistry)
    (calls : List ToolCallInfo) (ts : Nat) :
    (gateTraceEvents step policy (evaluateBatch policy reg calls) ts).length = 2 * calls.length := by
  induction calls with
  | nil => simp [gateTraceEvents, evaluateBatch]
  | cons c cs ih =>
    simp [gateTraceEvents, evaluateBatch] at ih ⊢
    omega

/-- Trace completeness: every proposed call in `calls` has both a `.proposal` event and a
`.decision` event matching `LeanAgent.decide policy reg call` in `gateTraceEvents`. -/
theorem gateTraceEvents_complete (step : Nat) (policy : Policy) (reg : ToolRegistry)
    (calls : List ToolCallInfo) (ts : Nat) (call : ToolCallInfo) (hc : call ∈ calls) :
    TraceEvent.proposal step call.id call.name (reg.effectOf call.name) call.arguments ts ∈
      gateTraceEvents step policy (evaluateBatch policy reg calls) ts ∧
    TraceEvent.decision step call.id call.name (reg.effectOf call.name) policy (LeanAgent.decide policy reg call) ts ∈
      gateTraceEvents step policy (evaluateBatch policy reg calls) ts := by
  simp only [gateTraceEvents, evaluateBatch, List.mem_flatMap, List.mem_map]
  constructor
  · refine ⟨{ call, effect := reg.effectOf call.name, decision := LeanAgent.decide policy reg call }, ⟨call, hc, rfl⟩, ?_⟩
    simp
  · refine ⟨{ call, effect := reg.effectOf call.name, decision := LeanAgent.decide policy reg call }, ⟨call, hc, rfl⟩, ?_⟩
    simp


/-! ## Rewritten calls, fail-closed defaults, built-in tools, and loop preparation -/

/-- The gate decision depends only on `call.name`, so rewriting arguments never changes the verdict. -/
theorem decide_args_independent (policy : Policy) (reg : ToolRegistry) (call : ToolCallInfo)
    (newArgs : Lean.Json) :
    LeanAgent.decide policy reg { call with arguments := newArgs } = LeanAgent.decide policy reg call := by
  rfl

/-- Under `Policy.readOnly`, an `allow` decision implies the tool has `Effect.read`. -/
theorem decide_readOnly_allow_implies_read (reg : ToolRegistry) (call : ToolCallInfo)
    (h : LeanAgent.decide .readOnly reg call = .allow) :
    reg.effectOf call.name = .read := by
  cases hEff : reg.effectOf call.name with
  | read => rfl
  | write =>
    have hDeny := decide_readOnly_denies_write reg call hEff
    simp [h, Decision.isAllow] at hDeny

/-- If an extension rewrites a call's arguments and `Policy.readOnly` allows the final call,
both the final call and original call have `Effect.read`. -/
theorem decide_readOnly_rewritten_no_write (reg : ToolRegistry) (call : ToolCallInfo)
    (newArgs : Lean.Json)
    (h : LeanAgent.decide .readOnly reg { call with arguments := newArgs } = .allow) :
    reg.effectOf ({ call with arguments := newArgs }).name = .read ∧ reg.effectOf call.name = .read := by
  have hRead := decide_readOnly_allow_implies_read reg { call with arguments := newArgs } h
  exact ⟨hRead, hRead⟩

/-- Empty registry fails closed: every tool name maps to `Effect.write`. -/
theorem effectOf_empty_is_write (name : String) :
    ({ entries := [] } : ToolRegistry).effectOf name = .write := by
  rfl

/-- Under `Policy.readOnly`, any tool absent from `reg.entries` is denied. -/
theorem decide_readOnly_denies_unknown (reg : ToolRegistry) (call : ToolCallInfo)
    (h : ∀ s ∈ reg.entries, s.name ≠ call.name) :
    (LeanAgent.decide .readOnly reg call).isAllow = false :=
  decide_readOnly_denies_write reg call (effectOf_unknown_is_write reg call.name h)

/-- Every shipped built-in `AgentTool` constructor carries the expected `Effect` label:
read-only tools (`read`, `ls`, `find`, `grep`, `calc`) are `.read` and mutating tools
(`bash`, `edit`, `write`) are `.write`. -/
theorem builtin_tools_effects (cwd : String) (offline : Bool) (protectedPaths : List String)
    (env : Array (String × Option String)) (lock : Std.Mutex Unit) :
    (readTool cwd protectedPaths).effect = .read ∧
    (lsTool cwd).effect = .read ∧
    (findTool cwd offline).effect = .read ∧
    (grepTool cwd offline protectedPaths).effect = .read ∧
    calcTool.effect = .read ∧
    (bashTool cwd env).effect = .write ∧
    (editTool cwd lock protectedPaths).effect = .write ∧
    (writeTool cwd lock).effect = .write := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The runtime registry built via `ToolRegistry.ofAgentTools` from the shipped built-in
`AgentTool`s agrees with `defaultRegistry` on every built-in tool name. -/
theorem builtin_registry_agrees_with_defaultRegistry (cwd : String) (offline : Bool)
    (protectedPaths : List String) (env : Array (String × Option String)) (lock : Std.Mutex Unit) :
    let reg := ToolRegistry.ofAgentTools #[
      readTool cwd protectedPaths, lsTool cwd, findTool cwd offline,
      grepTool cwd offline protectedPaths, calcTool,
      bashTool cwd env, editTool cwd lock protectedPaths, writeTool cwd lock
    ]
    reg.effectOf "read" = defaultRegistry.effectOf "read" ∧
    reg.effectOf "ls" = defaultRegistry.effectOf "ls" ∧
    reg.effectOf "find" = defaultRegistry.effectOf "find" ∧
    reg.effectOf "grep" = defaultRegistry.effectOf "grep" ∧
    reg.effectOf "calc" = defaultRegistry.effectOf "calc" ∧
    reg.effectOf "bash" = defaultRegistry.effectOf "bash" ∧
    reg.effectOf "edit" = defaultRegistry.effectOf "edit" ∧
    reg.effectOf "write" = defaultRegistry.effectOf "write" := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Any `Preparation.prepared` value produced by `LeanAgent.Loop` carries a proof that
`LeanAgent.decide policy reg call = .allow`. -/
theorem preparation_prepared_implies_allowed {policy : Policy} {reg : ToolRegistry}
    {call : ToolCallInfo} {tool : AgentTool} {args : Lean.Json}
    {hAllow : LeanAgent.decide policy reg call = .allow}
    (_p : Preparation policy reg := .prepared call tool args hAllow) :
    LeanAgent.decide policy reg call = .allow :=
  hAllow

/-- Under `Policy.readOnly`, any `Preparation.prepared` value reaching `executePrepared`
(sequential or parallel) has `Effect.read`. -/
theorem preparation_readOnly_implies_read {reg : ToolRegistry}
    {call : ToolCallInfo} {tool : AgentTool} {args : Lean.Json}
    {hAllow : LeanAgent.decide .readOnly reg call = .allow}
    (_p : Preparation .readOnly reg := .prepared call tool args hAllow) :
    reg.effectOf call.name = .read :=
  decide_readOnly_allow_implies_read reg call hAllow

/-- A truncated (`.length`) assistant response produces an error result with `durationMs = none`,
never executing the tool. -/
theorem truncatedToolResult_never_executes (call : ToolCallInfo) :
    (truncatedToolResult call).isError = true ∧ (truncatedToolResult call).durationMs = none := by
  exact ⟨rfl, rfl⟩

end LeanAgentProofs
