import IsingI.Solution
import Lean
open Lean in
set_option maxHeartbeats 40000000 in
run_cmd do
  let decls : Array Name := #[``QFTModel.Ising3D.QuantumFieldTheory.exists_nonzero_qft_limit, ``QFTModel.Ising3D.QuantumFieldTheory.every_subsequential_limit_is_qft, ``QFTModel.Ising3D.QuantumFieldTheory.exists_non_gaussian_qft_limit, ``QFTModel.Ising3D.QuantumFieldTheory.every_subsequential_limit_is_non_gaussian_qft, ``QFTModel.Ising3D.QuantumFieldTheory.ScalingLimit.exists_weakly_convergent_subsequence, ``QFTModel.Ising3D.QuantumFieldTheory.ScalingLimit.mixed_moments_converge, ``QFTModel.Ising3D.QuantumFieldTheory.EuclideanField.exists_nonzero_euclidean_scaling_limit, ``QFTModel.Ising3D.QuantumFieldTheory.EuclideanField.subsequential_limit_has_os_moments, ``QFTModel.Ising3D.QuantumFieldTheory.EuclideanField.subsequential_limit_has_correlation_kernel, ``QFTModel.Ising3D.QuantumFieldTheory.EuclideanField.exists_positive_reflected_pairing, ``QFTModel.Ising3D.QuantumFieldTheory.NonGaussianity.exists_non_gaussian_subsequential_limit, ``QFTModel.Ising3D.QuantumFieldTheory.NonGaussianity.exists_euclidean_limit_with_separated_connected_moment, ``QFTModel.Ising3D.StatisticalMechanics.exists_unique_critical_free_state, ``QFTModel.Ising3D.StatisticalMechanics.critical_magnetization, ``QFTModel.Ising3D.StatisticalMechanics.four_point_comparison, ``QFTModel.Ising3D.StatisticalMechanics.fourth_cumulant_gap]
  for n in decls do
    let t := (← getConstInfo n).type
    IO.println s!"{n} {hash t}"
    IO.println (repr t)
