module

public import UniqueCFT.Analysis.Rigidity.Velocity.LogNormalize
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Compare a corrected leaf with the reference velocity at the root.
Changing the logarithmic scale costs at most one root radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r C : ℝ} {x p A V : E}

theorem root_dist (hr : 0 < r) (hC : 1 ≤ C) (_hx : ‖x‖ ≤ r) (hp : ‖p‖ ≤ r)
    (hA : ‖A - (-Real.log r) • (p-x)‖ ≤ 20*r)
    (hv : ‖V + A - LogBound.frequency p • p‖ ≤ C*‖p‖) :
    ‖(-Real.log r) • x - V‖ ≤ (C+21)*r := by
  have hg : ‖(-Real.log r - LogBound.frequency p) • p‖ ≤ r := by
    by_cases h : p = 0
    · simpa [h] using hr.le
    have ht := norm_pos_iff.mpr h
    rw [LogBound.frequency,neg_sub_neg,norm_smul,Real.norm_eq_abs,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ht hp)),mul_comm]
    exact (LogBound.log_gap ht hp).trans (sub_le_self _ ht.le)
  have he : (-Real.log r) • x - V =
      (A - (-Real.log r) • (p-x)) - (V+A-LogBound.frequency p • p) +
        (-Real.log r - LogBound.frequency p) • p := by
    rw [smul_sub,sub_smul]
    abel
  have h₀ : 0 ≤ C := zero_le_one.trans hC
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add hA (hv.trans
      (mul_le_mul_of_nonneg_left hp h₀)))) hg).trans_eq (by ring))

end UniqueCFT.Rigidity.Velocity.Grove
end
