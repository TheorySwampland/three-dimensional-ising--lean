import UniqueCFT.Limit.DilationUnit
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open UniqueCFT

#check scaling_limit_has_dimension
#print axioms full_weak_limit_has_dimension
#print axioms scaling_limit_has_dimension
#print axioms dilated_law_eq
#print axioms exists_scaling_exponent
#print axioms exists_rpow_of_positive_scale_ratios
#print axioms normalizedFieldLaw_dilate

open Lean in
run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames do
    if m == `Reference || (m.toString.splitOn ".").contains "Challenge" then
      throwError "unexpected import {m}"
  let permitted := #[`propext, `Classical.choice, `Quot.sound]
  let axioms ← collectAxioms ``full_weak_limit_has_dimension
  for ax in axioms do
    unless permitted.contains ax do
      throwError "unexpected axiom {ax}"
  IO.println s!"Verified {env.allImportedModuleNames.size} imports."

