import UniqueCFT.Observation.FiniteDifference.Covariance
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open UniqueCFT.Observation
#check likelihood_difference_holder
#check likelihood_quotient_covariance
#check logCovariance_eq_covariance

open Lean in
run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames do
    if m == `Reference || (m.toString.splitOn ".").contains "Challenge" then
      throwError "Unexpected reference or challenge module {m}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let decls : Array Name := #[
    ``logResidual_eq_ratio,
    ``logResidual_nonneg,
    ``logResidual_add_reverse,
    ``abs_sub_le_log,
    ``jeffreys_le_log_square,
    ``logResidual_le_log_square,
    ``LogSquareBound.symm,
    ``LogSquareBound.integrable_majorant,
    ``LogSquareBound.integral_majorant_le,
    ``LogSquareBound.integrable_residual,
    ``LogSquareBound.integrable_log,
    ``integral_residual_eq_entropy,
    ``integral_ratio_error_eq_entropy,
    ``jeffreys_bound,
    ``LogSquareBound.integral_residual_le,
    ``IsDensity.abs_expectation_le_one,
    ``IsDensity.centered_bound,
    ``IsDensity.centered_expectation,
    ``IsDensity.integral_centered_zero,
    ``logCovariance_sub,
    ``likelihood_increment_le,
    ``likelihood_difference_le,
    ``likelihood_difference_quotient,
    ``likelihood_difference_holder,
    ``IsDensity.isProbabilityMeasure,
    ``IsDensity.integral_densityMeasure,
    ``IsDensity.integrable_densityMeasure_iff,
    ``LogSquareBound.of_memLp,
    ``LogSquareBound.memLp_contrast,
    ``logCovariance_eq_covariance,
    ``likelihood_quotient_covariance]
  for decl in decls do
    let axs ← collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax}"
    IO.println s!"{decl} {axs}"
  IO.println s!"Verified {env.allImportedModuleNames.size} imports and {decls.size} declarations."
