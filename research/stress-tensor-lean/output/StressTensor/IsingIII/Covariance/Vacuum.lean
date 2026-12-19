module

public import StressTensor.IsingIII.Covariance.Subtraction
public import StressTensor.IsingIII.Covariance.Remainder

/-! The locally subtracted vacuum pair on arbitrary smooth compactly
supported real tests. The subtraction retains the same lattice tensor
and the same two-point coefficient throughout. -/

@[expose] public section
namespace StressTensor.IsingIII.Covariance

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology
open scoped ContDiff

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw} {Δ : ℝ}
    {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ} {A D : Tensor}

/-- Subtract the constant and quadratic jets of the even part of the
test. Absolute convergence on both sides and the full mesh limit follow
from the actual two-point clause of the given realization. -/
theorem vacuum (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hA : A.IsSymm) (htA : A.trace = 0) (hD : D.IsSymm) (htD : D.trace = 0)
    (h : Point 2 → ℝ) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    (∀ a : ℝ, 0 < a → Summable (fun y : Site =>
      |latticeCovariance ν ℓ A D y * remainder h (latticePoint a y)|)) ∧
    Integrable (fun x => C / radius x ^ 6 * contract A (transform (inversionMatrix x) D) *
      remainder h x) volume ∧
    Tendsto (fun a : ℝ => (a ^ 3)⁻¹ *
      ∑' y, latticeCovariance ν ℓ A D y * remainder h (latticePoint a y))
      (𝓝[>] 0) (𝓝 (∫ x, C / radius x ^ 6 * contract A (transform (inversionMatrix x) D) *
        remainder h x)) :=
  subtracted_of_bound hT.stressTwoPoint hA htA hD htD
    (continuous_remainder h hh) (remainder_bound h hh hc)

/-- Even the sums of absolute values converge to the integral of the
absolute value, so cancellation between distant cells is unnecessary. -/
theorem vacuum_abs (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hA : A.IsSymm) (htA : A.trace = 0) (hD : D.IsSymm) (htD : D.trace = 0)
    (h : Point 2 → ℝ) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    Integrable (fun x => |C / radius x ^ 6 * contract A (transform (inversionMatrix x) D) *
      remainder h x|) volume ∧
    Tendsto (fun a : ℝ => (a ^ 3)⁻¹ *
      ∑' y, |latticeCovariance ν ℓ A D y * remainder h (latticePoint a y)|)
      (𝓝[>] 0) (𝓝 (∫ x, |C / radius x ^ 6 * contract A (transform (inversionMatrix x) D) *
        remainder h x|)) := by
  have hd := decay hT.stressTwoPoint hA htA hD htD
  have hf := remainder_bound h hh hc
  have hl := scaled_limit (g := fun y => |latticeCovariance ν ℓ A D y|)
    (f := fun x => |remainder h x|)
    (F := fun x => |C / radius x ^ 6 * contract A (transform (inversionMatrix x) D) *
      remainder h x|) (by simpa only [abs_abs] using hd) (by simpa only [abs_abs] using hf)
    (fun x hx => by
      refine (tendsto_scaledSample hT.stressTwoPoint hA htA hD htD
        (continuous_remainder h hh) hx).abs.congr fun a => ?_
      rw [scaledSample, scaledSample, abs_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ a ^ 6)])
  simpa only [abs_mul] using hl.2

end StressTensor.IsingIII.Covariance
