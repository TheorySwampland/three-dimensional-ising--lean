import UniqueCFT.Limit.Classification
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open UniqueCFT

#check UniqueCFT.classifies_nonzero_limits
#check UniqueCFT.classifies_of_weak_limit
#print axioms UniqueCFT.classifies_nonzero_limits
#print axioms UniqueCFT.classifies_of_weak_limit
#print axioms UniqueCFT.ratio_of_two_nonzero_limits
#print axioms UniqueCFT.reflected_moment_ne_zero
#print axioms UniqueCFT.scale_covariant_rescale
#print axioms UniqueCFT.scale_dimension_unique
#print axioms UniqueCFT.rescale_injective
#print axioms UniqueCFT.mixedMoment_dilation

open Lean in
run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames do
    if m == `Reference || (m.toString.splitOn ".").contains "Challenge" then
      throwError "Unexpected reference or challenge module {m}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for decl in #[``classifies_nonzero_limits, ``classifies_of_weak_limit] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax}"
  IO.println s!"Verified {env.allImportedModuleNames.size} imports."
