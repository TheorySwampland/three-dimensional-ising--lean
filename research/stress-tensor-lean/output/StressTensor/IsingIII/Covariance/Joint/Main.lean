module

public import StressTensor.IsingIII.Covariance.Joint.Pair
import Mathlib.MeasureTheory.Integral.Prod

/-! The vacuum stress pair on a smooth compact two-point test. The
support may cross the diagonal and the test need not factor. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology
open scoped ContDiff

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw} {Δ : ℝ}
    {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ} {A D : Tensor}

/-- Subtract at each original base point, before summing over the
displacement. Both the signed and absolute sums converge on the full mesh. -/
theorem vacuum (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hA : A.IsSymm) (htA : A.trace = 0) (hD : D.IsSymm) (htD : D.trace = 0)
    (H : Point 2 × Point 2 → ℝ) (hh : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) :
    (∀ a : ℝ, 0 < a → Summable (fun w : Site × Site =>
      |latticeCovariance ν ℓ A D w.2 * subtracted H (latticePoint a w.1, latticePoint a w.2)|)) ∧
    Integrable (fun p : Point 2 × Point 2 =>
      C / radius p.2 ^ 6 * contract A (transform (inversionMatrix p.2) D) * subtracted H p) volume ∧
    Tendsto (fun a : ℝ => ∑' w : Site × Site,
      latticeCovariance ν ℓ A D w.2 * subtracted H (latticePoint a w.1, latticePoint a w.2))
      (𝓝[>] 0) (𝓝 (∫ p : Point 2 × Point 2,
        C / radius p.2 ^ 6 * contract A (transform (inversionMatrix p.2) D) * subtracted H p)) ∧
    Tendsto (fun a : ℝ => ∑' w : Site × Site,
      |latticeCovariance ν ℓ A D w.2 * subtracted H (latticePoint a w.1, latticePoint a w.2)|)
      (𝓝[>] 0) (𝓝 (∫ p : Point 2 × Point 2,
        |C / radius p.2 ^ 6 * contract A (transform (inversionMatrix p.2) D) * subtracted H p|)) :=
  pair_limit hT.stressTwoPoint hA htA hD htD (controlled_subtracted hh hc)

/-- Equivalently, perform the relative-coordinate sum and integral first. -/
theorem vacuum_iterated (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hA : A.IsSymm) (htA : A.trace = 0) (hD : D.IsSymm) (htD : D.trace = 0)
    (H : Point 2 × Point 2 → ℝ) (hh : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) :
    Tendsto (fun a : ℝ => ∑' m : Site, ∑' d : Site, latticeCovariance ν ℓ A D d *
      remainder (fun t => H (latticePoint a m, latticePoint a m + t)) (latticePoint a d))
      (𝓝[>] 0) (𝓝 (∫ y, ∫ x, C / radius x ^ 6 *
        contract A (transform (inversionMatrix x) D) * remainder (fun t => H (y, y + t)) x)) := by
  obtain ⟨hs, hi, hl, _⟩ := pair_limit hT.stressTwoPoint hA htA hD htD (controlled_subtracted hh hc)
  rw [Measure.volume_eq_prod] at hi hl
  rw [integral_prod _ hi] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (hs a ha).of_abs.tsum_prod

end StressTensor.IsingIII.Covariance.Joint
end
