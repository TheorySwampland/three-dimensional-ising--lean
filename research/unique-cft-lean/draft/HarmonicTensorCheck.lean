import UniqueCFT.Entropy.Kosaki.Tensor.Commutation
import UniqueCFT.Lattice.Strip.Window.Dual.Lift
import UniqueCFT.Lattice.Strip.Window.Comparison.Product
import Lean.Elab.Command
import Lean.Util.CollectAxioms

#print axioms UniqueCFT.Entropy.Kosaki.TensorModel.centralizer
#print axioms UniqueCFT.StripWindow.Germ.exterior_left
#print axioms UniqueCFT.StripWindow.Comparison.product
open Lean in
run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames do
    if m == `Reference || (m.toString.splitOn ".").contains "Challenge" then
      throwError "Unexpected challenge or reference import {m}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let decls : Array Name := #[
    ``UniqueCFT.Entropy.Kosaki.FullCorner,
    ``UniqueCFT.Entropy.Kosaki.FullCorner.equalizer,
    ``UniqueCFT.Entropy.Kosaki.TensorModel,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.Row.Tuple,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.Row.commute,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.Row.diagonal,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.Row.diagonal_apply,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.Row.diagonal_inner,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.Row.entry,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.Row.entry_apply,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.Row.entry_mem,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.Row.entry_sum,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.Row.fixed,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.Row.invariant,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.Row.orbit,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.Row.projection,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.Row.put,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.Row.put_apply,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.Row.support,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.act,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.act_mul,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.act_norm,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.act_one,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.act_pair,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.act_star,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.add_left,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.add_right,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.bicommutant_left,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.bicommutant_right,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.bilinear,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.centralizer,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.commute_act,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.continuous_left,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.continuous_right,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.corner_commute,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.embed,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.embed_dense,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.embed_inner,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.embed_norm,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.embed_pair,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.ext_act,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.ext_pair,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.left_full,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.leg,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.norm_pair,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.reverse,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.reverse_act,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.right_full,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.slice,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.slice_commute,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.slice_inner,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.smul_left,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.smul_right,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.strong_of_pair,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.sum_left,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.sum_right,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.transfer,
    ``UniqueCFT.Entropy.Kosaki.TensorModel.transfer_sandwich,
    ``UniqueCFT.StripWindow.Comparison.act_pair,
    ``UniqueCFT.StripWindow.Comparison.first,
    ``UniqueCFT.StripWindow.Comparison.norm_le_exterior,
    ``UniqueCFT.StripWindow.Comparison.observation_pair,
    ``UniqueCFT.StripWindow.Comparison.pair,
    ``UniqueCFT.StripWindow.Comparison.product,
    ``UniqueCFT.StripWindow.Comparison.product_strong,
    ``UniqueCFT.StripWindow.Comparison.read_pair,
    ``UniqueCFT.StripWindow.Comparison.second,
    ``UniqueCFT.StripWindow.Comparison.strong_pair,
    ``UniqueCFT.StripWindow.Comparison.vacuum_factor,
    ``UniqueCFT.StripWindow.Germ.act_of_reads,
    ``UniqueCFT.StripWindow.Germ.correction_eq,
    ``UniqueCFT.StripWindow.Germ.embed_tensor,
    ``UniqueCFT.StripWindow.Germ.empty_correction,
    ``UniqueCFT.StripWindow.Germ.exterior_generated_left,
    ``UniqueCFT.StripWindow.Germ.exterior_generated_right,
    ``UniqueCFT.StripWindow.Germ.exterior_left,
    ``UniqueCFT.StripWindow.Germ.exterior_right,
    ``UniqueCFT.StripWindow.Germ.generator_left,
    ``UniqueCFT.StripWindow.Germ.generator_right,
    ``UniqueCFT.StripWindow.Germ.generators_self,
    ``UniqueCFT.StripWindow.Germ.localMultiplier_eq,
    ``UniqueCFT.StripWindow.Germ.multiply_one,
    ``UniqueCFT.StripWindow.Germ.projection_act,
    ``UniqueCFT.StripWindow.Germ.projection_empty,
    ``UniqueCFT.StripWindow.Germ.reads_act,
    ``UniqueCFT.StripWindow.Germ.update_left,
    ``UniqueCFT.StripWindow.Germ.update_right]
  for decl in decls do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
  IO.println s!"Checked {decls.size} declarations and {env.allImportedModuleNames.size} imports."
