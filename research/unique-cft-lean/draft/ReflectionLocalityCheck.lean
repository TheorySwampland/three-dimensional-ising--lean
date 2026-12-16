import UniqueCFT.Conformal.Modular.Locality.Direct
import UniqueCFT.Conformal.Modular.Locality.Transfer
import UniqueCFT.Entropy.Planar.Split.SeedEntry
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open UniqueCFT.GNS.Spectrum.Wick UniqueCFT.Entropy.Planar

#print axioms dense_halfHeated_set
#print axioms Locality.horizontal_extension
#print axioms seed_adapted

open Lean in
run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames do
    if (m.toString.splitOn ".").any (fun s => s == "Reference" || s == "Challenge") then
      throwError "Unexpected reference or challenge module {m}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let decls := #[``axis_apply, ``heated_translation_vector, ``heated_translation,
    ``heated_zero_of_ray, ``timeHeat_total, ``measurable_spatial_local, ``direction_future,
    ``translate_ball, ``plane_total_of_bounded, ``local_record_total, ``translate_mem_halfHeated,
    ``dense_halfHeated, ``dense_halfHeated_set, ``Locality.horizontal_pairing,
    ``Locality.horizontal_extension, ``seed_record, ``seed_lower, ``seed_apply, ``seed_op,
    ``seed_adjoint, ``seed_compression, ``seed_adapted]
  for decl in decls do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
  IO.println s!"Verified {decls.size} declarations and {env.allImportedModuleNames.size} imports."
