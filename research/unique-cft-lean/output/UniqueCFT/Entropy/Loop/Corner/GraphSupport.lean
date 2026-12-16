module

public import UniqueCFT.Entropy.Loop.Corner.Graph
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Supporting lines of the centered profile. On the arc the normal
is selected by the vertical coordinate. Beyond tangency an extremal
normal realizes equality. Both statements include the sharp corner. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Real Set

variable {s β y α : ℝ}

theorem normal_cos (hb : β ∈ Ioo 0 (π/2)) (ha : α ∈ Icc (-(β/2)) (β/2)) :
    cos (β/2) ≤ cos α := by
  rw [← cos_abs α]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (((half_angle hb).2.trans (half_lt_self pi_pos)).le) (abs_le.mpr ha)

private theorem support_tail (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2))
    (ha : α ∈ Icc (-(β/2)) (β/2)) (hy : s*sin (β/2) < y) :
    cos α * ((s - sin (β/2)*y)/cos (β/2)) + sin α*y ≤ s := by
  have h := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ha.2)
    (show β/2-α ≤ π by linarith only [ha.1,(corner_angle hb).2])
  have he := mul_nonneg (sub_nonneg.mpr hy.le) h
  have ht := mul_nonneg (mul_nonneg hs (half_cos_pos hb).le)
    (sub_nonneg.mpr (cos_le_one (β/2-α)))
  rw [sin_sub] at he
  rw [cos_sub] at ht
  have hc := congrArg (fun t => s * cos α * t) (sin_sq_add_cos_sq (β/2))
  rw [← mul_div_assoc,← le_sub_iff_add_le,div_le_iff₀ (half_cos_pos hb)]
  linarith only [he,ht,hc]

theorem profile_support (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2))
    (ha : α ∈ Icc (-(β/2)) (β/2)) (y : ℝ) :
    cos α * profile s β y + sin α*y ≤ s := by
  rcases le_or_gt |y| (s*sin (β/2)) with hy|hy
  · rw [profile_arc hy]
    apply (le_abs_self _).trans
    rw [← sq_le_sq₀ (abs_nonneg _) hs,sq_abs]
    calc
      _ = ((√(s^2-y^2))^2+y^2)*(sin α^2+cos α^2) -
          (sin α*√(s^2-y^2)-cos α*y)^2 := by ring
      _ ≤ s^2 := by
        rw [sq_sqrt (profile_radicand hs hy),sin_sq_add_cos_sq,sub_add_cancel,mul_one]
        exact sub_le_self _ (sq_nonneg _)
  rw [profile_tail hy]
  rcases le_total 0 y with h|h
  · simpa only [abs_of_nonneg h] using support_tail hs hb ha hy
  have ha' : -α ∈ Icc (-(β/2)) (β/2) := ⟨neg_le_neg ha.2,neg_le.mp ha.1⟩
  simpa only [cos_neg,sin_neg,abs_of_nonpos h,neg_mul_neg] using support_tail hs hb ha' hy

theorem profile_contact (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) (y : ℝ) :
    ∃ α ∈ Icc (-(β/2)) (β/2), cos α * profile s β y + sin α*y = s := by
  have hh := neg_le_self (half_pos hb.1).le
  rcases le_or_gt |y| (s*sin (β/2)) with hy|hy
  · have hi : y ∈ Icc (s*sin (-(β/2))) (s*sin (β/2)) := by
      rw [sin_neg,mul_neg]
      exact abs_le.mp hy
    obtain ⟨a,ha,he⟩ := intermediate_value_Icc hh
      (continuous_const.mul continuous_sin).continuousOn hi
    change s * sin a = y at he
    refine ⟨a,ha,?_⟩
    have he' : √(s^2-y^2) = s*cos a := by
      have hp := (half_cos_pos hb).le.trans (normal_cos hb ha)
      rw [← he,mul_pow,show s^2-s^2*sin a^2 = (s*cos a)^2 by
        rw [mul_pow]
        linarith only [congrArg (fun t => s^2*t) (sin_sq_add_cos_sq a)],
        sqrt_sq (mul_nonneg hs hp)]
    rw [profile_arc hy,he',← he]
    linarith only [congrArg (fun t => s*t) (sin_sq_add_cos_sq a)]
  rw [profile_tail hy]
  have hc := half_cos_pos hb
  rcases le_total 0 y with h|h
  · refine ⟨β/2,right_mem_Icc.mpr hh,?_⟩
    rw [mul_div_cancel₀ _ hc.ne',abs_of_nonneg h,sub_add_cancel]
  refine ⟨-(β/2),left_mem_Icc.mpr hh,?_⟩
  rw [cos_neg,sin_neg,mul_div_cancel₀ _ hc.ne',abs_of_nonpos h]
  ring

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
