module

public import StressTensor.IsingIII.Covariance.Slice.Limit
public import StressTensor.IsingIII.Covariance.Slice.Polarization

/-! Remove the common diagonal calibration from the shear and normal
bond readings. Absolute summability holds at every integer height. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Slice

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology
open StressTensor.Measurement (shear shear_lattice shear_symmetric shear_trace)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} {C : ℝ} {A : Tensor} {Z : SpinConfiguration → Site → ℝ}

/-- Raw correlation at height n and transverse displacement p. -/
def planeCorrelation (ν : CriticalState) (Z : SpinConfiguration → Site → ℝ)
    (n : ℕ) (p : ℤ × ℤ) : ℝ :=
  ∫ σ, Z σ 0 * Z σ (planeSite n p) ∂ν.val.toMeasure

/-- Zero transverse momentum in the original lattice units. -/
def planeSum (ν : CriticalState) (Z : SpinConfiguration → Site → ℝ) (n : ℕ) : ℝ :=
  ∑' p, planeCorrelation ν Z n p

theorem planeCorrelation_eq (ν : CriticalState) (hD : 0 < ℓ.1)
    (hZ : ∀ σ x, contract A (latticeTensor ℓ σ x) = -Z σ x / ℓ.1)
    (n : ℕ) (p : ℤ × ℤ) :
    planeCorrelation ν Z n p = ℓ.1 ^ 2 * latticeCovariance ν ℓ A A (planeSite n p) := by
  rw [planeCorrelation, latticeCovariance, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [hZ]
  field_simp

theorem summable_reading (ht : HasStressTwoPoint ν z ℓ C K) (hD : 0 < ℓ.1)
    (hZ : ∀ σ x, contract A (latticeTensor ℓ σ x) = -Z σ x / ℓ.1) (n : ℕ) :
    Summable (fun p => |planeCorrelation ν Z n p|) := by
  refine ((summable_plane ht A A n).mul_left (ℓ.1 ^ 2)).congr fun p => ?_
  simp only [planeCorrelation_eq ν hD hZ, abs_mul, abs_of_nonneg (sq_nonneg ℓ.1)]

theorem tendsto_reading (ht : HasStressTwoPoint ν z ℓ C K) (hD : 0 < ℓ.1)
    (hZ : ∀ σ x, contract A (latticeTensor ℓ σ x) = -Z σ x / ℓ.1)
    (hA : A.IsSymm) (htA : A.trace = 0) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * planeSum ν Z n) atTop
      (𝓝 (ℓ.1 ^ 2 * (Real.pi * C / 4 * contract A (tt (Pi.single 2 1) A)))) := by
  refine ((tendsto_plane ht hA htA hA htA).const_mul (ℓ.1 ^ 2)).congr fun n => ?_
  simp only [planeSum, planeCorrelation_eq ν hD hZ, tsum_mul_left]
  exact mul_left_comm ..

/-- In the shear channel the limiting coefficient is strictly positive
when the original stress coefficient is positive. -/
theorem tendsto_shear (ht : HasStressTwoPoint ν z ℓ C K) (hD : 0 < ℓ.1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * planeSum ν bondDifference n) atTop
      (𝓝 (ℓ.1 ^ 2 * (Real.pi * C / 2))) := by
  have h := tendsto_reading ht hD (shear_lattice ℓ) shear_symmetric shear_trace
  rwa [shear_pair, show Real.pi * C / 4 * 2 = Real.pi * C / 2 by ring] at h

/-- The axial normal polarization has no transverse traceless part. -/
theorem tendsto_normal (ht : HasStressTwoPoint ν z ℓ C K) (hD : 0 < ℓ.1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * planeSum ν normalBond n) atTop (𝓝 0) := by
  have h := tendsto_reading ht hD (normal_lattice ℓ) normal_symmetric normal_trace
  rwa [normal_pair, mul_zero, mul_zero] at h

theorem tendsto_axis (ht : HasStressTwoPoint ν z ℓ C K) (hD : 0 < ℓ.1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 6 * shearCorrelation ν n) atTop
      (𝓝 (ℓ.1 ^ 2 * (2 * C))) := by
  refine ((Measurement.shear_limit ht).const_mul (ℓ.1 ^ 2)).congr fun n => ?_
  exact mul_div_cancel₀ _ (pow_ne_zero _ hD.ne')

end StressTensor.IsingIII.Covariance.Slice
end
