import UniqueCFT.Entropy.WordPurifies
import Lean.Elab.Command
import Lean.Util.CollectAxioms

#check UniqueCFT.Entropy.PulseWord.Algebra.Chart.row_duality
#check UniqueCFT.Entropy.PulseWord.Algebra.purifies
#print axioms UniqueCFT.Entropy.PulseWord.Algebra.Chart.row_duality
#print axioms UniqueCFT.Entropy.PulseWord.Algebra.purifies

open Lean in
run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames do
    if m == `Reference || (m.toString.splitOn ".").contains "Challenge" then
      throwError "Unexpected challenge or reference import {m}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let decls : Array Name := #[
    ``UniqueCFT.Entropy.PulseWord.Algebra.Chart.exteriorRow,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Chart.exteriorRow_adjoint,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Chart.exteriorRow_apply,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Chart.exteriorRow_mem,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Chart.exteriorRow_penalty,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Chart.exteriorRow_score,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Chart.exteriorRow_surjective,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Chart.exteriorRow_vector,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Chart.norm_unit_sq,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Chart.rowGap,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Chart.rowGap_continuous,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Chart.rowGap_integrable,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Chart.rowGap_zero,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Chart.rowObjective,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Chart.rowObjective_le,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Chart.rowObjective_upper,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Chart.rowResolvent,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Chart.rowResolvent_convex,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Chart.rowResolvent_direct,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Chart.rowResolvent_dual,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Chart.rowResolvent_lower,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Chart.rowResolvent_sharp,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Chart.rowVector,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Chart.rowVector_apply,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Chart.row_duality,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Chart.row_information,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Chart.row_information_of_duality,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.block_negative,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.block_positive,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.common_perp,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.complexGain,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.direct,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.directScore,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.directSpace,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.direct_gain,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.direct_orthogonal_dual,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.dual,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.dualScore,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.dualSpace,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.dual_gain,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.gain,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.gain_bdd,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.gain_le,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.gain_split,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.inner_pair,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.intertwiners,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.offDiagonal,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.offDiagonal_apply,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.offDiagonal_mem,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.pair,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.pair_mem,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.projection_simultaneous,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.range_direct,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.range_dual,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.relation,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.score_duality,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.score_split,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.simultaneous,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.simultaneous_mem,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.simultaneous_pair,
    ``UniqueCFT.Entropy.PulseWord.Algebra.Purification.simultaneous_star,
    ``UniqueCFT.Entropy.PulseWord.Algebra.row_integrable,
    ``UniqueCFT.Entropy.PulseWord.Algebra.row_integral,
    ``UniqueCFT.Entropy.PulseWord.Algebra.row_inversion]
  for decl in decls do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
  IO.println s!"Checked {decls.size} declarations and {env.allImportedModuleNames.size} imports."
