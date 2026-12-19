module

public import StressTensor.IsingIII.Covariance.Template.Basic
public import Mathlib.Probability.Moments.Variance
import StressTensor.IsingIII.Covariance.Template.Nonzero
import StressTensor.IsingIII.Covariance.Template.Activity.Main
import StressTensor.IsingIII.Covariance.Template.Block.Main
import StressTensor.IsingIII.Covariance.Template.Upper.Main

/-! A fixed finite-range tensor with a nondegenerate moving stress law
has volume-order variance and a uniform small-interval bound. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology
open ProbabilityTheory (variance)

variable {ν : CriticalState} {B : SpinConfiguration → Site → Tensor} {r : ℕ}
    {C : ℝ} {H : Point 2 → Tensor}

/-- The positive coefficient in the moving law forces a visible local
change. Its pattern can be repeated in mutually separated blocks. -/
theorem anti_concentration (hB : IsFixed ν B r) (hm : HasMoving ν B C) (hC : 0 < C)
    (hH : IsTensorTest H) (hs : HasShear H) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ),
      c / a ^ 3 ≤ (∫ σ, (templateSum B H a σ) ^ 2 ∂ν.val.toMeasure) ∧
      ∀ b L : ℝ, 0 ≤ L →
        ν.val.toMeasure.real {σ | |templateSum B H a σ - b| ≤ L} ≤
          M * (1 + L) * a ^ (3 / 2 : ℝ) :=
  Block.bounds ν (2 * r) (templateSum B H)
    (fun _ ha => Upper.continuous_templateSum hB ha hH)
    (fun _ ha => Activity.localIncrement hB ha hH)
    (Activity.active hB hH (test_change hB hm hC hH hs))

/-- The same constant controls the variance from above and all closed
intervals, including singletons. All bounds are for the original law. -/
theorem fluctuation (hB : IsFixed ν B r) (hm : HasMoving ν B C) (hC : 0 < C)
    (hH : IsTensorTest H) (hs : HasShear H) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ),
      c / a ^ 3 ≤ variance (templateSum B H a) ν.val.toMeasure ∧
      variance (templateSum B H a) ν.val.toMeasure ≤ M / a ^ 3 ∧
      ∀ b L : ℝ, 0 ≤ L →
        ν.val.toMeasure.real {σ | |templateSum B H a σ - b| ≤ L} ≤
          M * (1 + L) * a ^ (3 / 2 : ℝ) := by
  obtain ⟨c, M, hc, hM, hl⟩ := anti_concentration hB hm hC hH hs
  obtain ⟨U, _, hu⟩ := Upper.variance_bound hB hm hH
  refine ⟨c, max M U, hc, hM.trans_le (le_max_left ..), ?_⟩
  filter_upwards [hl, Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with a h ha
  obtain ⟨ha, ha'⟩ := ha
  refine ⟨h.1.trans_eq (Upper.variance_eq_second hB ha hH).symm,
    (hu a ha ha'.le).trans (div_le_div_of_nonneg_right (le_max_right ..) (pow_nonneg ha.le _)),
    fun b L hL => (h.2 b L hL).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left ..) (add_nonneg zero_le_one hL))
    (Real.rpow_nonneg ha.le _)

end StressTensor.IsingIII.Covariance.Template
end
