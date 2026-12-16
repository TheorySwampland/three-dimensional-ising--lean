module

public import UniqueCFT.Entropy.Loop.Corner.Sharp
public import UniqueCFT.Entropy.Loop.ForceSupport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The upper shoulder followed by its tangent line. Beyond height
twice the radius the graph is exactly affine, for all acute angles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Set Real

variable {β s x y T : ℝ}

theorem acute_sine (hb : β ∈ Ioo 0 (π/2)) : 0 < sin β :=
  sin_pos_of_pos_of_lt_pi hb.1 (hb.2.trans (half_lt_self pi_pos))

theorem acute_cosine (hb : β ∈ Ioo 0 (π/2)) : 0 < cos β :=
  cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans hb.1,hb.2⟩

theorem tangent_eq (hb : β ∈ Ioo 0 (π/2)) (s y : ℝ) :
    sin β * tangent (2*s-y) (tan (β/2)) y = cos β*y+s*(1-cos β) := by
  have ht := tan_pos_of_pos_of_lt_pi_div_two (half_pos hb.1)
    (by linarith only [hb.1,hb.2] : β / 2 < π / 2)
  have hc : cos β ≠ -1 := by linarith only [acute_cosine hb]
  rw [tangent,sin_eq_two_mul_tan_half_div_one_add_tan_half_sq,
    cos_eq_two_mul_tan_half_div_one_sub_tan_half_sq β hc]
  field_simp
  ring

theorem shoulder_le (hb : β ∈ Ioo 0 (π/2)) (s : ℝ) (hy : 0 < y) :
    sin β * abscissa s β y ≤ cos β*y+s*(1-cos β) := by
  rw [← tangent_eq hb]
  exact mul_le_mul_of_nonneg_left (reach_le_tangent s hy
    ⟨tan_pos_of_pos_of_lt_pi_div_two (half_pos hb.1)
      (by linarith only [hb.1,hb.2]),le_rfl⟩) (acute_sine hb).le

theorem shoulder_eq (hb : β ∈ Ioo 0 (π/2)) (hs : 0 ≤ s) (hy : 2*s < y) :
    sin β * abscissa s β y = cos β*y+s*(1-cos β) := by
  have he : ¬ y ≤ (2*s-y)*tan (β/2)^2 := not_le.mpr
    ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.le) (sq_nonneg _)).trans_lt
      ((mul_nonneg zero_le_two hs).trans_lt hy))
  rw [abscissa,reach,ite_eq_right he,tangent_eq hb]

theorem shoulder_diff (hb : β ∈ Ioo 0 (π/2)) (hs : 0 ≤ s)
    (hT : 2*s < T) (hy : 2*s < y) :
    abscissa s β T - abscissa s β y = (T-y)/sin β*cos β := by
  apply mul_left_cancel₀ (acute_sine hb).ne'
  rw [mul_sub,shoulder_eq hb hs hT,shoulder_eq hb hs hy,← mul_assoc,
    mul_div_cancel₀ _ (acute_sine hb).ne']
  ring

theorem shoulder_below (hb : β ∈ Ioo 0 (π/2)) (hs : 0 ≤ s)
    (hT : 2*s < T) (hy : 0 < y) (h : y ≤ T) :
    abscissa s β y ≤ abscissa s β T := by
  apply le_of_mul_le_mul_left _ (acute_sine hb)
  rw [shoulder_eq hb hs hT]
  exact (shoulder_le hb s hy).trans
    (add_le_add (mul_le_mul_of_nonneg_left h (acute_cosine hb).le) le_rfl)

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
