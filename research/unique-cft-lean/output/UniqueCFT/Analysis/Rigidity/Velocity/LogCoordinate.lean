module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Passage from coordinate logarithms to the logarithm of the norm.
A component which is small compared to the full vector pays for
its own potentially large logarithmic discrepancy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.LogBound

open Finset
open scoped RealInnerProductSpace

theorem log_gap {r s : ℝ} (hs : 0 < s) (hr : s ≤ r) :
    s*(Real.log r-Real.log s) ≤ r-s := by
  have ht := Real.log_le_sub_one_of_pos (div_pos (hs.trans_le hr) hs)
  rw [Real.log_div (hs.trans_le hr).ne' hs.ne'] at ht
  refine (mul_le_mul_of_nonneg_left ht hs.le).trans_eq ?_
  rw [mul_sub,mul_div_cancel₀ _ hs.ne',mul_one]

private theorem scalar {r t v C : ℝ} (hC : 0 ≤ C) (ht : |t| ≤ r)
    (h : |v-t*Real.log t| ≤ C*|t|) :
    |v-Real.log r*t| ≤ (C+1)*r := by
  have h₁ : |t*(Real.log r-Real.log t)| ≤ r := by
    by_cases hh : t = 0
    · simpa only [hh,zero_mul] using ht
    have hp := abs_pos.mpr hh
    rw [abs_mul,← Real.log_abs t,abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hp ht))]
    exact (log_gap hp ht).trans (sub_le_self _ hp.le)
  rw [show v-Real.log r*t = (v-t*Real.log t)-t*(Real.log r-Real.log t) by ring]
  exact (abs_sub _ _).trans ((add_le_add (h.trans (mul_le_mul_of_nonneg_left ht hC)) h₁).trans_eq
    (by ring))

theorem coordinate {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (B : OrthonormalBasis ι ℝ E) (x u : E) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, |⟪B i,u⟫ - ⟪B i,x⟫ * Real.log ⟪B i,x⟫| ≤ C * |⟪B i,x⟫|) :
    ‖u-Real.log ‖x‖ • x‖ ≤ (Fintype.card ι : ℝ)*(C+1)*‖x‖ := by
  conv_lhs => rw [← B.sum_repr' (u-Real.log ‖x‖ • x)]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (C+1)*‖x‖) fun i _ => ?_).trans_eq ?_
  · rw [norm_smul,B.norm_eq_one,mul_one,Real.norm_eq_abs,inner_sub_right,real_inner_smul_right]
    exact scalar hC (by simpa only [B.norm_eq_one,one_mul] using
      abs_real_inner_le_norm (B i) x) (h i)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]

end UniqueCFT.Rigidity.Velocity.LogBound
end
