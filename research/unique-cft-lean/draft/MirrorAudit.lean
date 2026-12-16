import UniqueCFT.Lattice.Mirror.Mixing
import UniqueCFT.Lattice.Mirror.Cover.Condition
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open UniqueCFT

open Lean in
set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  for mod in env.allImportedModuleNames do
    if mod == `Reference || (mod.toString.splitOn ".").contains "Challenge" then
      throwError "Unexpected reference or challenge import: {mod}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let decls : Array Name := #[
    ``Mirror.splits_foldedBox,
    ``Mirror.sector_expansion,
    ``Mirror.planeAvg_conv,
    ``Mirror.residual_pair,
    ``Mirror.crossing_product,
    ``Mirror.odd_bound,
    ``Mirror.even_odd_bound,
    ``Mirror.agree_le_wired,
    ``Mirror.half_preserved,
    ``Mirror.disagree_le_of_wired,
    ``Mirror.exists_plane_quarter,
    ``Mirror.exists_finite_patch_bound,
    ``Mirror.exists_patch_bound,
    ``Mirror.exists_single_boundary,
    ``Mirror.exists_even_odd_shell,
    ``Mirror.exists_prediction,
    ``Mirror.exists_odd_relative,
    ``Mirror.exists_even_odd_relative,
    ``Mixing.mass_box_free,
    ``Mixing.tendsto_box_average,
    ``Mixing.SpinLocal.memLp_two,
    ``Mixing.SpinLocal.integral_translate,
    ``Mixing.SpinLocal.integral_mirror_odd,
    ``Mixing.exists_even_exterior,
    ``Mixing.exists_even_boxes,
    ``Mixing.exists_mirror_exterior,
    ``Mixing.exists_even_odd_exterior,
    ``Mixing.exists_even_odd_boxes]
  for decl in decls do
    let axs ← collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do throwError "Bad axiom {ax} at {decl}"
    IO.println s!"{decl}: {axs}"
  IO.println s!"Checked {env.allImportedModuleNames.size} imports, {decls.size} theorems."
