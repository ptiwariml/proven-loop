-- Copyright (c) 2026 Praveen Tiwari
-- SPDX-License-Identifier: LicenseRef-MITNC-1.0

import LeanAgent.Core

/-! A tiny pure, non-coding example tool (`calc`) demonstrating pluggable `Effect.read` tools. -/
namespace LeanAgent
open Lean

set_option autoImplicit false

private def calcSchema : Json := obj [
  ("type", toJson "object"),
  ("required", toJson #["op", "a", "b"]),
  ("properties", obj [
    ("op", obj [("type", toJson "string"), ("enum", toJson #["add", "sub", "mul", "div"]),
                ("description", toJson "Arithmetic operation")]),
    ("a", obj [("type", toJson "number"), ("description", toJson "Left operand")]),
    ("b", obj [("type", toJson "number"), ("description", toJson "Right operand")])
  ])
]

private def jsonFloat? (j : Json) : Option Float :=
  match j with
  | .num n => some n.toFloat
  | _ => none

/-- Pure arithmetic evaluation for `calc`. -/
def evalCalc (op : String) (a b : Float) : Except String Float :=
  match op with
  | "add" => .ok (a + b)
  | "sub" => .ok (a - b)
  | "mul" => .ok (a * b)
  | "div" => if b == 0.0 then .error "Division by zero" else .ok (a / b)
  | other => .error s!"Unknown op: {other}"

/-- Safe, read-only arithmetic tool (no filesystem, network, or shell access). -/
def calcTool : AgentTool where
  tool := {
    name := "calc"
    description := "Evaluate a basic arithmetic expression (add, sub, mul, div) on two numbers."
    parameters := calcSchema
  }
  effect := .read
  label := "calc"
  execute := fun _ args _ _ => do
    let op := str args "op"
    let some a := (field? args "a").bind jsonFloat?
      | throw <| IO.userError "calc: 'a' must be a number"
    let some b := (field? args "b").bind jsonFloat?
      | throw <| IO.userError "calc: 'b' must be a number"
    match evalCalc op a b with
    | .ok v => return { content := #[.text (toString v)] }
    | .error e => throw <| IO.userError s!"calc: {e}"

end LeanAgent
