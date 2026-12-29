#!/usr/bin/env bash
# Copyright (c) 2026 Praveen Tiwari
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
#
# Negative control: mutate Policy.readOnly in LeanAgent/Gate.lean so write tools are allowed,
# and verify that 'lake build LeanAgentProofs' FAILS. Restores the file on exit.
set -euo pipefail

GATE_FILE="LeanAgent/Gate.lean"
BACKUP="$(mktemp)"
cp "$GATE_FILE" "$BACKUP"

cleanup() {
  cp "$BACKUP" "$GATE_FILE"
  rm -f "$BACKUP"
}
trap cleanup EXIT

python3 -c '
p = "LeanAgent/Gate.lean"
s = open(p).read()
old = "| .write => .deny s!\"Policy read-only denies write tool \\\"{call.name}\\\"\""
new = "| .write => .allow"
assert old in s, "mutation target line not found in LeanAgent/Gate.lean"
open(p, "w").write(s.replace(old, new, 1))
'

echo "Running mutated proof build (expected to FAIL)..."
if lake build LeanAgentProofs >/tmp/mutation-check.log 2>&1; then
  echo "ERROR: Mutated LeanAgent/Gate.lean still passed proof build!"
  cat /tmp/mutation-check.log
  exit 1
else
  echo "PASS: Mutation check caught by proof build (exit non-zero as expected)."
fi
