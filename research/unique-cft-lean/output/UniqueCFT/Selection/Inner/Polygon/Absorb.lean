module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The loss from the time shift and the singular moment is dominated
by the averaging length times the square-root gain in polygon order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Set Real


namespace PolygonLabel

variable {n v α γ E D J : ℝ}

theorem length_lower (hn : 1 ≤ n) (hv : 0 < v) (hl : v ^ (-(8:ℝ)) ≤ n) :
    n ^ (7/8:ℝ) ≤ n*v := by
  have hp := zero_lt_one.trans_le hn
  have hu := rpow_le_rpow_of_nonpos (rpow_pos_of_pos hv _) hl (by norm_num : -(1/8:ℝ) ≤ 0)
  rw [← rpow_mul hv.le, show -(8:ℝ) * -(1/8) = 1 by norm_num, rpow_one] at hu
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hu hp.le)
  simpa only [rpow_one, show (1:ℝ) + -(1/8) = 7/8 by norm_num] using
    rpow_add hp 1 (-(1/8:ℝ))

theorem factor_le (hn : 1 ≤ n) (hv : 0 < v) (hl : v ^ (-(8:ℝ)) ≤ n)
    (hα : α ≤ 1/8) (hγ : γ ≤ 1/4) :
    (n*v) ^ α * n ^ γ ≤ n*v * n ^ (-(1/2:ℝ)) := by
  have hp := zero_lt_one.trans_le hn
  have hu := mul_pos hp hv
  have hh : n ^ (γ+1/2) ≤ (n*v) ^ (1-α) := by
    refine (rpow_le_rpow_of_exponent_le hn
      (show γ+1/2 ≤ (7/8:ℝ)*(1-α) by linarith only [hα,hγ])).trans ?_
    rw [rpow_mul hp.le]
    exact rpow_le_rpow (rpow_nonneg hp.le _) (length_lower hn hv hl) (by linarith only [hα])
  have hi := mul_le_mul_of_nonneg_left hh (rpow_pos_of_pos hu α).le
  rw [← rpow_add hu,show α + (1-α) = 1 by ring, rpow_one,rpow_add hp,← mul_assoc] at hi
  rw [rpow_neg hp.le, ← div_eq_mul_inv, le_div_iff₀ (rpow_pos_of_pos hp _)]
  exact hi

theorem absorb (hn : 1 ≤ n) (hv : 0 < v) (hl : v ^ (-(8:ℝ)) ≤ n)
    (hα : α ∈ Icc 0 (1/8)) (hγ : γ ∈ Icc 0 (1/4))
    (hE : 0 ≤ E) (hD : 0 ≤ D) (hJ : 1 ≤ J) :
    16 * (E * ((n*v)^α * n^γ) * J) + 16 * D ≤
      n*v * (16 * (E + D) * n ^ (-(1/2:ℝ)) * J) := by
  have hu := (one_le_rpow hn (by norm_num : (0:ℝ) ≤ 7/8)).trans (length_lower hn hv hl)
  have hi := one_le_mul_of_one_le_of_one_le (one_le_rpow hu hα.1) (one_le_rpow hn hγ.1)
  have hj := zero_le_one.trans hJ
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (factor_le hn hv hl hα.2 hγ.2) hE) hj
  have h₂ := le_mul_of_one_le_right hD
    (one_le_mul_of_one_le_of_one_le (hi.trans (factor_le hn hv hl hα.2 hγ.2)) hJ)
  linarith only [h₁,h₂]

end PolygonLabel

end UniqueCFT.Selection.FiniteArm
end
