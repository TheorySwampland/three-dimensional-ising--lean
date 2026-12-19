module

public import StressTensor.IsingIII.Covariance.Slice.Reading

/-! Ratios of uncalibrated lattice correlations at zero transverse momentum
on the planes perpendicular to the third axis. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Slice

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology
open StressTensor.Measurement (shear_lattice shear_eventually_pos)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} {C : ℝ}

/-- Both denominators of the raw observables are eventually positive. -/
theorem eventually_positive (ht : HasStressTwoPoint ν z ℓ C K) (hD : 0 < ℓ.1) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop,
      0 < (n : ℝ) ^ 2 * shearCorrelation ν n ∧ 0 < planeSum ν bondDifference n := by
  have hp : 0 < ℓ.1 ^ 2 * (Real.pi * C / 2) := by positivity
  filter_upwards [eventually_gt_atTop (0 : ℕ), shear_eventually_pos ht hC,
    (tendsto_shear ht hD).eventually_const_lt hp] with n hn hA hs
  exact ⟨mul_pos (by positivity) hA, pos_of_mul_pos_right hs (by positivity)⟩

theorem shear_ratio (ht : HasStressTwoPoint ν z ℓ C K) (hD : 0 < ℓ.1) (hC : 0 < C) :
    Tendsto (fun n : ℕ => planeSum ν bondDifference n / ((n : ℝ) ^ 2 * shearCorrelation ν n))
      atTop (𝓝 (Real.pi / 4)) := by
  have hl := (tendsto_shear ht hD).div (tendsto_axis ht hD) (by positivity)
  have he : ℓ.1 ^ 2 * (Real.pi * C / 2) / (ℓ.1 ^ 2 * (2 * C)) = Real.pi / 4 := by
    field_simp
    ring
  rw [he] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [Pi.div_apply]
  rw [show (n : ℝ) ^ 6 = (n : ℝ) ^ 4 * (n : ℝ) ^ 2 by ring, mul_assoc]
  exact mul_div_mul_left _ _ (by positivity)

theorem normal_ratio (ht : HasStressTwoPoint ν z ℓ C K) (hD : 0 < ℓ.1) (hC : 0 < C) :
    Tendsto (fun n : ℕ => planeSum ν normalBond n / planeSum ν bondDifference n)
      atTop (𝓝 0) := by
  have hl := (tendsto_normal ht hD).div (tendsto_shear ht hD) (by positivity)
  rw [zero_div] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact mul_div_mul_left _ _ (by positivity)

/-- At zero transverse momentum the shear ratio tends to π/4 and the
normal channel is negligible relative to the shear channel. -/
theorem zero_momentum {μ : FieldLaw} {Δ : ℝ} {T : StressInsertion}
    (hD : 0 < ℓ.1) (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    (∀ n, Summable (fun p => |planeCorrelation ν bondDifference n p|) ∧
      Summable (fun p => |planeCorrelation ν normalBond n p|)) ∧
    (∀ᶠ n : ℕ in atTop,
      0 < (n : ℝ) ^ 2 * shearCorrelation ν n ∧ 0 < planeSum ν bondDifference n) ∧
    Tendsto (fun n : ℕ => planeSum ν bondDifference n / ((n : ℝ) ^ 2 * shearCorrelation ν n))
      atTop (𝓝 (Real.pi / 4)) ∧
    Tendsto (fun n : ℕ => planeSum ν normalBond n / planeSum ν bondDifference n)
      atTop (𝓝 0) := by
  have ht := hT.stressTwoPoint
  exact ⟨fun n => ⟨summable_reading ht hD (shear_lattice ℓ) n,
      summable_reading ht hD (normal_lattice ℓ) n⟩,
    eventually_positive ht hD hC, shear_ratio ht hD hC, normal_ratio ht hD hC⟩

end StressTensor.IsingIII.Covariance.Slice
end
