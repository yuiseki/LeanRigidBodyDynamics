/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanRigidBodyDynamics

/-!
# Axiom audit

Every declaration in the namespace `RigidBodyDynamics` is checked to depend on nothing
but Lean's three standard axioms.  An unfinished proof would show up as `sorryAx`, and
`native_decide` as an extra axiom; either makes `lake build` fail.  New theorems are
covered without being listed here.
-/

open Lean Elab Command in
run_cmd liftTermElabM do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc n _ =>
    if (`RigidBodyDynamics).isPrefixOf n then acc.push n else acc
  if names.size < 30 then
    throwError "only {names.size} declarations found: the audit is not looking at the library"
  for n in names do
    for a in ← collectAxioms n do
      unless allowed.contains a do
        logError m!"{n} depends on the axiom {a}"
