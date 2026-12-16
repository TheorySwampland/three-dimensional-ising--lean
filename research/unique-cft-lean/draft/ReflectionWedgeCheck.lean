import UniqueCFT.Field.Ordered.WedgeTotal
import UniqueCFT.Conformal.Modular.Bisognano.Boundary
import UniqueCFT.Conformal.Modular.Bisognano.BoostPhase
import UniqueCFT.Conformal.Modular.Bisognano.Cyclic
import UniqueCFT.Conformal.Modular.Bisognano.Weyl
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open UniqueCFT.GNS UniqueCFT.GNS.Spectrum.Wick.Pair UniqueCFT.Modular.Bisognano

#print axioms total_wedge_words
#print axioms joint_upper
#print axioms boostPhase_angle
#print axioms cyclic_localAlg
#print axioms boost_weyl

open Lean in
run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames do
    if (m.toString.splitOn ".").any (fun s => s == "Reference" || s == "Challenge") then
      throwError "Unexpected reference or challenge module {m}"
    if `UniqueCFT.Lattice |>.isPrefixOf m then
      throwError "Unexpected lattice dependency {m}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let decls := #[``tailMomentum_dual, ``dual_of_tailMomentum, ``physicsFourier_integral,
      ``joint_flat_spectrum, ``joint_spectrum, ``spectral_local_zero,
      ``jointFrequency_support, ``joint_zero_of_ball, ``WedgeWord.exists_patch,
      ``wedge_cut_mem, ``total_wedge_words, ``inner_joint_zero_of_local, ``zero_of_local_orthogonal,
      ``kernel_lower, ``kernel_upper, ``joint_congr, ``joint_lower, ``joint_upper,
      ``boostPhase, ``boostPhase_angle, ``commutant_fix, ``cyclic_localAlg,
      ``NullRotation.proper, ``NullRotation.preserves, ``NullRotation.unitary,
      ``Implements.eq, ``Implements.image, ``weyl, ``vacuum_weyl, ``vacuum_vertical,
      ``weyl_image, ``vertical_image, ``boost_weyl, ``boost_vertical]
  for decl in decls do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
  IO.println s!"Verified {decls.size} declarations and {env.allImportedModuleNames.size} imports."
