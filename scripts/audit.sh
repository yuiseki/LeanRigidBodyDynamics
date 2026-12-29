#!/usr/bin/env bash
# Source checks run by CI next to `lake build` (which checks the axioms of
# every declaration in LeanRigidBodyDynamics/Axioms.lean): no unfinished
# proof or escape hatch, and the root file imports every module except the
# examples and the audit.
set -euo pipefail
cd "$(dirname "$0")/.."
fail=0
lib=LeanRigidBodyDynamics
if grep -R -nE '^[^`]*\b(sorry|admit|native_decide)\b' $lib $lib.lean | grep -v 'Axioms.lean'; then fail=1; fi
if grep -R -nE '^\s*((private|protected|noncomputable)\s+)*axiom\s' $lib $lib.lean; then fail=1; fi
if grep -R -nE '@\[extern|implemented_by|\bunsafe\b' $lib $lib.lean; then fail=1; fi
if grep -nE '^import .*(Examples|Axioms)' $lib.lean; then fail=1; fi
for f in $(find $lib -name '*.lean' ! -name Examples.lean ! -name Axioms.lean); do
  m=$(echo "${f%.lean}" | tr / .)
  if ! grep -qx "import $m" $lib.lean; then echo "$m is not imported by $lib.lean"; fail=1; fi
done
exit $fail
