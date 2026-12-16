import UniqueCFT.Conformal.ConverseTransfer
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  for mod in env.allImportedModuleNames do
    if mod == `Reference || (mod.toString.splitOn ".").contains "Challenge" then
      throwError "Unexpected reference module: {mod}"
  let results : Array Name := #[
    ``UniqueCFT.sqLength_specialMap, ``UniqueCFT.specialMap_injective,
    ``UniqueCFT.exists_transverse_unit, ``UniqueCFT.specialDenom_translate_pos,
    ``UniqueCFT.axisReflection_orthogonal, ``UniqueCFT.specialMap_translate,
    ``UniqueCFT.inversion_of_special, ``UniqueCFT.conformal_of_special,
    ``UniqueCFT.special_covariant_at_of_inversion, ``UniqueCFT.special_covariant_of_conformal,
    ``UniqueCFT.ward_of_inversion, ``UniqueCFT.ward_of_conformal,
    ``UniqueCFT.conformal_iff_similarity_and_ward, ``UniqueCFT.conformal_covariant_rescale,
    ``UniqueCFT.conformal_covariant_congr, ``UniqueCFT.WardIdentity.congr,
    ``UniqueCFT.WardIdentity.rescale, ``UniqueCFT.conformal_of_field, ``UniqueCFT.ward_of_field,
    ``UniqueCFT.conformal_of_rescaled_kernel, ``UniqueCFT.ward_of_rescaled_kernel]
  for decl in results do
    let axioms ← collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    IO.println s!"OK {decl} {axioms}"
  IO.println s!"Checked {results.size} declarations, {env.allImportedModuleNames.size} imports."
