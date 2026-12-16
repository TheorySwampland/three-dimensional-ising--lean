import IsingI
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! A fresh environment for the Ising I proofs. The reference statements
are built in a separate environment only for the comparator. -/

set_option autoImplicit false
set_option pp.proofs false

open Lean in
set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  for m in modules do
    if m == `Reference || (m.toString.splitOn ".").contains "Challenge" then
      throwError "Unexpected reference module in the solution imports: {m}"
  for stem in ["IsingI", "QFTModel", "QFTInfra", "OSReconstruction", "AtlasTangent",
      "ConstructiveQFT", "PositiveFourth", "NonzeroQFT", "NonGaussianQFT"] do
    let n := (modules.filter fun m => m.toString.startsWith (stem ++ ".")).size
    IO.println s!"{stem}: {n} imported modules"
  IO.println s!"Checked {modules.size} imports without any challenge or reference modules."
  let permitted := #[`propext, `Classical.choice, `Quot.sound]
  let results : Array Name := #[
    ``IsingI.exists_nonzero_qft_limit,
    ``IsingI.every_subsequential_limit_is_qft,
    ``IsingI.exists_non_gaussian_qft_limit,
    ``IsingI.every_subsequential_limit_is_non_gaussian_qft,
    ``IsingI.exists_nonzero_qft_limit_for,
    ``IsingI.exists_non_gaussian_qft_limit_for,
    ``IsingI.FieldLimit.toNonGaussian,
    ``IsingI.unique_non_gaussian_reconstruction,
    ``IsingI.reconstruction_unique,
    ``IsingI.exists_nonzero_qft_limit_all_tests,
    ``IsingI.exists_non_gaussian_qft_limit_all_tests,
    ``IsingI.variance_multiplier,
    ``IsingI.cumulant_scale,
    ``IsingI.truncated_fourth_scale,
    ``IsingI.exists_qft_iff_variance,
    ``IsingI.exists_non_gaussian_qft_iff_variance,
    ``IsingI.every_limit_qft_iff_variance,
    ``IsingI.every_limit_non_gaussian_qft_iff_variance,
    ``IsingI.weak_limit_scale,
    ``IsingI.exists_common_variance_subsequence,
    ``IsingI.exists_common_variance_mesh,
    ``IsingI.variance_as_weak_limit,
    ``IsingI.variance_qft,
    ``IsingI.FieldLimit.variance_units,
    ``IsingI.NonGaussianLimit.variance_units,
    ``IsingI.uniformBubble,
    ``IsingI.Window.raw_gap,
    ``IsingI.Window.variance_upper,
    ``IsingI.Window.transfer,
    ``IsingI.non_gaussian_at_test,
    ``IsingI.NonGaussianLimit.not_gaussian,
    ``IsingI.NonGaussianLimit.separated_fourth,
    ``IsingI.NonGaussianLimit.separated,
    ``IsingI.square_bubble,
    ``IsingI.four_point_comparison,
    ``IsingI.four_point_eq_of_repeat,
    ``IsingI.fourth_cumulant_gap,
    ``QFTModel.Ising3D.QuantumFieldTheory.exists_nonzero_qft_limit,
    ``QFTModel.Ising3D.QuantumFieldTheory.every_subsequential_limit_is_qft,
    ``QFTModel.Ising3D.QuantumFieldTheory.exists_non_gaussian_qft_limit,
    ``QFTModel.Ising3D.QuantumFieldTheory.every_subsequential_limit_is_non_gaussian_qft,
    ``QFTModel.Ising3D.QuantumFieldTheory.ScalingLimit.exists_weakly_convergent_subsequence,
    ``QFTModel.Ising3D.QuantumFieldTheory.ScalingLimit.mixed_moments_converge,
    ``QFTModel.Ising3D.QuantumFieldTheory.EuclideanField.exists_nonzero_euclidean_scaling_limit,
    ``QFTModel.Ising3D.QuantumFieldTheory.EuclideanField.subsequential_limit_has_os_moments,
    ``QFTModel.Ising3D.QuantumFieldTheory.EuclideanField.subsequential_limit_has_correlation_kernel,
    ``QFTModel.Ising3D.QuantumFieldTheory.EuclideanField.exists_positive_reflected_pairing,
    ``QFTModel.Ising3D.QuantumFieldTheory.NonGaussianity.exists_non_gaussian_subsequential_limit,
    ``QFTModel.Ising3D.QuantumFieldTheory.NonGaussianity.exists_euclidean_limit_with_separated_connected_moment,
    ``QFTModel.Ising3D.StatisticalMechanics.exists_unique_critical_free_state,
    ``QFTModel.Ising3D.StatisticalMechanics.critical_magnetization,
    ``QFTModel.Ising3D.StatisticalMechanics.four_point_comparison,
    ``QFTModel.Ising3D.StatisticalMechanics.fourth_cumulant_gap]
  for decl in results do
    unless (env.find? decl).any (·.isTheorem) do
      throwError "Expected a theorem: {decl}"
    let axioms ← collectAxioms decl
    for a in axioms do
      unless permitted.contains a do
        throwError "Unpermitted axiom {a} in {decl}"
    IO.println s!"{decl} depends on {axioms}"
  IO.println s!"Checked {results.size} theorem dependencies."

#check @IsingI.exists_nonzero_qft_limit
#check @IsingI.exists_nonzero_qft_limit_all_tests
#check @IsingI.every_subsequential_limit_is_qft
#check @IsingI.exists_non_gaussian_qft_limit
#check @IsingI.exists_non_gaussian_qft_limit_all_tests
#check @IsingI.every_subsequential_limit_is_non_gaussian_qft
#check @IsingI.unique_non_gaussian_reconstruction
#check @IsingI.square_bubble
#check @IsingI.four_point_comparison
#check @IsingI.fourth_cumulant_gap

#print IsingI.FieldLimit
#print IsingI.NonGaussianLimit
#print QFTModel.Ising3D.QuantumFieldTheory.IsSchwingerFamilyOf
#print QFTModel.Ising3D.QuantumFieldTheory.IsWightmanReconstruction
#print QFTModel.Ising3D.QuantumFieldTheory.HasNegativeFourthCumulants
#print QFTModel.Ising3D.QuantumFieldTheory.HasNonzeroTruncatedFourPoint
