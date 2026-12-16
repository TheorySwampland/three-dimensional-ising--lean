module

public import UniqueCFT.Analysis.Rigidity.Velocity.LogNormalize
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A logarithmic estimate on a vector controls its norm and its radial
component. Applied to the differential of a map, the same bounds also
control the differential of its squared norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open LogBound
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x v : E} {C η R : ℝ} {f : E → E}

private theorem radius_aux (h : ‖v - frequency x • x‖ ≤ C * ‖x‖) (hx : ‖x‖ ≤ 1) :
    ‖v‖ ≤ C * ‖x‖ + (-Real.log ‖x‖) * ‖x‖ := by
  have hn := (norm_sub_norm_le v (frequency x • x)).trans h
  rw [frequency,norm_smul_of_nonneg (neg_nonneg.mpr
    (Real.log_nonpos (norm_nonneg x) hx))] at hn
  exact sub_le_iff_le_add.mp hn

theorem radius_le (hC : 1 ≤ C) (hR : R ≤ 1) (hx : ‖x‖ ≤ R)
    (h : ‖v - frequency x • x‖ ≤ C * ‖x‖) : ‖v‖ ≤ C * R + R * |Real.log R| := by
  have hr := (norm_nonneg x).trans hx
  apply (radius_aux h (hx.trans hR)).trans
  rw [abs_of_nonpos (Real.log_nonpos hr hR)]
  have hh := Real.log_nonpos hr hR
  rcases (norm_nonneg x).eq_or_lt with he|he
  · rw [← he,mul_zero,mul_zero,add_zero]
    exact add_nonneg (mul_nonneg (zero_le_one.trans hC) hr)
      (mul_nonneg hr (neg_nonneg.mpr hh))
  linarith only [log_gap he hx,mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr hx),
    mul_le_mul_of_nonpos_right hx hh]

theorem radial (h : ‖v - frequency x • x‖ ≤ C * ‖x‖) :
    (-Real.log ‖x‖ - C) * ‖x‖^2 ≤ ⟪x,v⟫ := by
  have hi := (abs_real_inner_le_norm x _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  rw [frequency,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at hi
  linarith only [(abs_le.mp hi).1]

theorem radial_pos (hx : ‖x‖ ≤ Real.exp (-(C+1))) (hn : x ≠ 0)
    (h : ‖v - frequency x • x‖ ≤ C * ‖x‖) : 0 < ⟪x,v⟫ := by
  have hp := norm_pos_iff.mpr hn
  have hl := Real.log_le_log hp hx
  rw [Real.log_exp] at hl
  exact (mul_pos (by linarith only [hl] : 0 < -Real.log ‖x‖ - C)
    (pow_pos hp 2)).trans_le (radial h)

theorem power_le (hC : 0 ≤ C) (hη : 0 < η) (hx : ‖x‖ ≤ 1)
    (h : ‖v - frequency x • x‖ ≤ C * ‖x‖) :
    ‖v‖ ≤ (C + 1/η) * ‖x‖ ^ (1-η) := by
  apply (radius_aux h hx).trans
  rcases (norm_nonneg x).eq_or_lt with he|he
  · rw [← he,mul_zero,mul_zero,add_zero]
    positivity
  rw [add_mul]
  apply add_le_add
  · refine mul_le_mul_of_nonneg_left ?_ hC
    exact (Real.rpow_one _).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge he hx (sub_le_self 1 hη.le))
  have hl := Real.neg_rpow_div_le_log he.le hη
  rw [neg_div] at hl
  refine (mul_le_mul_of_nonneg_right (neg_le.mp hl) he.le).trans_eq ?_
  rw [sub_eq_add_neg,Real.rpow_add he,Real.rpow_one]
  ring

theorem energy_le (hf : DifferentiableAt ℝ f x)
    (h : ‖fderiv ℝ f x v - frequency (f x) • f x‖ ≤ C * ‖f x‖) :
    (-Real.log (‖f x‖^2) - 2*C) * ‖f x‖^2 ≤ fderiv ℝ (fun y => ‖f y‖^2) x v := by
  rw [hf.hasFDerivAt.norm_sq.fderiv,Real.log_pow,Nat.cast_ofNat,two_smul]
  change _ ≤ ⟪f x,fderiv ℝ f x v⟫ + ⟪f x,fderiv ℝ f x v⟫
  linarith only [radial h]

end UniqueCFT.Rigidity.Velocity.Grove
end
