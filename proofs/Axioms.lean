-- Copyright (c) 2026 Praveen Tiwari
-- SPDX-License-Identifier: LicenseRef-MITNC-1.0
-- Derived from aws-samples/sample-minimal-lean-agent (MIT-0)

import Lean
import LeanAgentProofs

/-! Whole-package axiom audit for `LeanAgentProofs`.

Run with `lake env lean proofs/Axioms.lean` after `lake build LeanAgentProofs`.
Walks every theorem in the `LeanAgentProofs` namespace in the compiled environment and fails
elaboration if any theorem depends on an axiom outside Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) — catching `sorryAx`, `native_decide`,
and custom axioms automatically without requiring a manual theorem list. -/

open Lean Meta

private def allowedAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

#eval show MetaM Unit from do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut bad : List (Name × List Name) := []
  for (name, cinfo) in env.constants.toList do
    if name.getRoot == `LeanAgentProofs && cinfo.isTheorem && !name.isInternal then
      let axioms := (← Lean.collectAxioms name).toList
      let disallowed := axioms.filter fun a => !allowedAxioms.contains a
      checked := checked + 1
      if !disallowed.isEmpty then
        bad := (name, disallowed) :: bad
  if checked == 0 then
    throwError "Axiom audit found 0 theorems in LeanAgentProofs!"
  if !bad.isEmpty then
    let lines := bad.map fun (n, ax) => s!"  {n}: {ax}"
    throwError s!"Disallowed axioms found in LeanAgentProofs:\n{"\n".intercalate lines}"
  IO.println s!"Axiom audit PASSED: {checked} theorems in LeanAgentProofs use only standard axioms (propext, Classical.choice, Quot.sound)."
