import UniqueCFT.Analysis.Hankel
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean UniqueCFT in
run_cmd do
  let env ← getEnv
  for mod in env.allImportedModuleNames do
    if mod == `Reference || (mod.toString.splitOn ".").contains "Challenge" then
      throwError "Unexpected reference or challenge import: {mod}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let decls : Array Name := #[
    ``HankelPositive.nonneg,
    ``HankelPositive.zero_above_half,
    ``HankelPositive.eq_zero_of_zero,
    ``strictAntiOn_or_constant_of_hankel,
    ``nonneg_of_antitone_tendsto_zero,
    ``integral_shift_difference,
    ``integral_complex_norm_sq,
    ``continuous_radialSlice,
    ``integral_radialSlice_sub,
    ``integrable_radialSlice_sub,
    ``RadialRP.second_diff,
    ``RadialRP.plane_positive,
    ``continuous_radialSecondDiff,
    ``integrable_radialSecondDiff,
    ``integral_radialSecondDiff,
    ``RadialRP.adjacent_difference_positive,
    ``adjacentDifference_mean_value,
    ``adjacentDifference_tendsto,
    ``RadialRP.hankel_derivative,
    ``RadialRP.strictAntiOn_or_coulomb,
    ``RadialRP.strict_or_coulomb]
  for decl in decls do
    let axioms ← collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    IO.println s!"OK {decl} {axioms}"
  IO.println s!"Confirmed {env.allImportedModuleNames.size} imports and {decls.size} declarations."
