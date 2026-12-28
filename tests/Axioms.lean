import Lean
import Microscaling

open Lean

run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless (`Microscaling).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"
    count := count + 1
  if count == 0 then throwError "no declarations checked"
  logInfo m!"Checked axioms of {count} library declarations"
