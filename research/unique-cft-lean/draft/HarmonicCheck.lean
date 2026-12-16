import UniqueCFT.Lattice.HarmonicExclusion
import Lean.Elab.Command
import Lean.Util.CollectAxioms

#check UniqueCFT.harmonic_zero_of_finite_punctures
#check UniqueCFT.not_coulomb
#print axioms UniqueCFT.not_coulomb

open Lean in
run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames do
    if m == `Reference || (m.toString.splitOn ".").contains "Challenge" then
      throwError "Unexpected reference or challenge module {m}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let decls : Array Name := #[
    ``UniqueCFT.laplacian3,
    ``UniqueCFT.differentiableAt_direction,
    ``UniqueCFT.laplacian3_congr,
    ``UniqueCFT.laplacian3_add,
    ``UniqueCFT.laplacian3_const_mul,
    ``UniqueCFT.laplacian3_sub,
    ``UniqueCFT.radius_sub_pos,
    ``UniqueCFT.radius_sub_sq,
    ``UniqueCFT.contDiffAt_radius_sub,
    ``UniqueCFT.contDiffAt_newton,
    ``UniqueCFT.partial_sq_dist,
    ``UniqueCFT.partial_radius_sub,
    ``UniqueCFT.partial_newton,
    ``UniqueCFT.second_partial_newton,
    ``UniqueCFT.laplacian3_newton,
    ``UniqueCFT.second_partial_nonpos_of_local_max,
    ``UniqueCFT.laplacian3_nonpos_of_local_max,
    ``UniqueCFT.maximum_principle3,
    ``UniqueCFT.harmonic_le_zero_of_finite_punctures,
    ``UniqueCFT.harmonic_zero_of_finite_punctures,
    ``UniqueCFT.norm_le_euclidean_radius,
    ``UniqueCFT.pair_radius_lower,
    ``UniqueCFT.harmonic_zero_of_two_profiles,
    ``UniqueCFT.fourth_deficit_zero_of_harmonic,
    ``UniqueCFT.not_coulomb_of_harmonic,
    ``UniqueCFT.not_coulomb]
  for decl in decls do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
  IO.println s!"Checked {decls.size} declarations and {env.allImportedModuleNames.size} imports."
