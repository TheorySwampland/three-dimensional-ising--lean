module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance.Response.Definition
import StressTensor.IsingIII.Covariance.Limit
import StressTensor.IsingIII.Covariance.Vacuum
import StressTensor.IsingIII.Covariance.Response
import StressTensor.IsingIII.Covariance.Slice.Main

/-! Coincident, long-wavelength and transverse stress measurements in the
normalization of one fixed stress realization. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance.Response

open QFTInfra.Foundation Filter MeasureTheory Matrix
open scoped Topology ContDiff

/-- The local covariance density integrates to the leading cross moment. -/
theorem scaled_cross_moment (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (Δ : ℝ) (ℓ : ℝ × ℝ) (T : StressInsertion) (C : ℝ)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (H G : Point 2 → Tensor) (hH : IsTensorTest H) (hG : IsTensorTest G) :
    Integrable (fun u => ∑' d : Site, latticeCovariance ν ℓ (H u) (G u) d) volume ∧
    Tendsto (fun a => a ^ 3 * (∫ σ, stressSum ℓ H a σ * stressSum ℓ G a σ ∂ν.val.toMeasure))
      (𝓝[>] 0) (𝓝 (∫ u, ∑' d : Site, latticeCovariance ν ℓ (H u) (G u) d)) := by
  exact ⟨StressTensor.IsingIII.Covariance.integrable_density hT.stressTwoPoint hH hG,
    StressTensor.IsingIII.Covariance.tendsto_cross_moment hT.stressTwoPoint hH hG⟩

/-- The two even Taylor subtractions suffice at the diagonal. -/
theorem subtracted_stress_covariance (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (Δ : ℝ) (ℓ : ℝ × ℝ) (T : StressInsertion) (C : ℝ)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (A D : Tensor) (hA : A.IsSymm) (htA : A.trace = 0) (hD : D.IsSymm) (htD : D.trace = 0)
    (h : Point 2 → ℝ) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    (∀ a : ℝ, 0 < a → Summable (fun y : Site =>
      |latticeCovariance ν ℓ A D y * remainder h (latticePoint a y)|)) ∧
    Integrable (fun x => C / radius x ^ 6 * contract A (transform (inversionMatrix x) D) *
      remainder h x) volume ∧
    Tendsto (fun a : ℝ => (a ^ 3)⁻¹ *
      ∑' y, latticeCovariance ν ℓ A D y * remainder h (latticePoint a y))
      (𝓝[>] 0) (𝓝 (∫ x, C / radius x ^ 6 * contract A (transform (inversionMatrix x) D) *
        remainder h x)) := by
  exact StressTensor.IsingIII.Covariance.vacuum hT hA htA hD htD h hh hc

/-- The cubic coefficient is the transverse traceless pairing at the given momentum. -/
theorem long_wave_response (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (Δ : ℝ) (ℓ : ℝ × ℝ) (T : StressInsertion) (C : ℝ)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (A D : Tensor) (hA : A.IsSymm) (htA : A.trace = 0) (hD : D.IsSymm) (htD : D.trace = 0)
    (k : Point 2) (hk : k ≠ 0) :
    (∀ a : ℝ, 0 < a → Summable (fun y : Site => |latticeCovariance ν ℓ A D y *
      (Real.cos (a * (k ⬝ᵥ latticePoint 1 y)) - 1 + (a * (k ⬝ᵥ latticePoint 1 y)) ^ 2 / 2)|)) ∧
    Tendsto (fun a : ℝ => (a ^ 3)⁻¹ * ∑' y, latticeCovariance ν ℓ A D y *
      (Real.cos (a * (k ⬝ᵥ latticePoint 1 y)) - 1 + (a * (k ⬝ᵥ latticePoint 1 y)) ^ 2 / 2))
      (𝓝[>] 0) (𝓝 (Real.pi ^ 2 * C * radius k ^ 3 / 24 * contract A (tt k D))) := by
  exact StressTensor.IsingIII.Covariance.long_wave hT hA htA hD htD hk

/-- The third-axis plane selects the transverse traceless polarization. -/
theorem plane_stress_limit (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (Δ : ℝ) (ℓ : ℝ × ℝ) (T : StressInsertion) (C : ℝ)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (A D : Tensor) (hA : A.IsSymm) (htA : A.trace = 0) (hD : D.IsSymm) (htD : D.trace = 0) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 4 *
        ∑' p : ℤ × ℤ, latticeCovariance ν ℓ A D (planeSite n p)) atTop
      (𝓝 (Real.pi * C / 4 * contract A (tt (Pi.single 2 1) D))) := by
  exact StressTensor.IsingIII.Covariance.Slice.tendsto_plane hT.stressTwoPoint hA htA hD htD

/-- The uncalibrated shear and normal ratios have positive denominators eventually. -/
theorem zero_transverse_momentum (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (Δ : ℝ) (ℓ : ℝ × ℝ) (T : StressInsertion) (C : ℝ)
    (hD : 0 < ℓ.1) (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    (∀ n, Summable (fun p => |planeCorrelation ν bondDifference n p|) ∧
      Summable (fun p => |planeCorrelation ν normalBond n p|)) ∧
    (∀ᶠ n : ℕ in atTop,
      0 < (n : ℝ) ^ 2 * shearCorrelation ν n ∧ 0 < planeSum ν bondDifference n) ∧
    Tendsto (fun n : ℕ => planeSum ν bondDifference n / ((n : ℝ) ^ 2 * shearCorrelation ν n))
      atTop (𝓝 (Real.pi / 4)) ∧
    Tendsto (fun n : ℕ => planeSum ν normalBond n / planeSum ν bondDifference n)
      atTop (𝓝 0) := by
  exact StressTensor.IsingIII.Covariance.Slice.zero_momentum hD hC hT

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance.Response
