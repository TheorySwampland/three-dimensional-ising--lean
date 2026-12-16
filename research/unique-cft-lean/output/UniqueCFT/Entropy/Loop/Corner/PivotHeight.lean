module

public import UniqueCFT.Entropy.Loop.Corner.Graph
public import UniqueCFT.Entropy.Loop.Corner.Pivot
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Vertical motion of the centered corner with the two ends fixed.
At tangency the arc formula coincides with the affine formula. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Real Set

def pivotHeight (s T β x : ℝ) := profile s β x + tan (β/2)*T - s/cos (β/2)

def pivotSpeed (s T β x : ℝ) := (T - max |x| (s*sin (β/2))) / (2*cos (β/2)^2)

theorem measurable_pivotHeight (s T β : ℝ) : Measurable (pivotHeight s T β) :=
  ((measurable_profile s β).add measurable_const).sub measurable_const

theorem measurable_pivotHeight₂ (s T : ℝ) :
    Measurable (fun p : ℝ × ℝ => pivotHeight s T p.1 p.2) := by
  unfold pivotHeight profile
  apply Measurable.sub _ (by fun_prop)
  apply Measurable.add _ (by simp only [tan_eq_sin_div_cos]; fun_prop)
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem measurable_pivotSpeed₂ (s T : ℝ) :
    Measurable (fun p : ℝ × ℝ => pivotSpeed s T p.1 p.2) := by
  unfold pivotSpeed
  fun_prop

variable {s T α β x : ℝ}

theorem pivot_half_angle (hb : β ∈ Icc 0 (π/2)) : β/2 ∈ Ioo (-(π/2)) (π/2) :=
  ⟨by linarith only [pi_pos,hb.1],by linarith only [pi_pos,hb.2]⟩

theorem pivot_cos_pos (hb : β ∈ Icc 0 (π/2)) : 0 < cos (β/2) :=
  cos_pos_of_mem_Ioo (pivot_half_angle hb)

theorem pivot_tan_mono : MonotoneOn (fun b => tan (b/2)) (Icc 0 (π/2)) :=
  fun _ ha _ hb hab => strictMonoOn_tan.monotoneOn (pivot_half_angle ha) (pivot_half_angle hb)
    (div_le_div_of_nonneg_right hab two_pos.le)

theorem pivot_tan_range (hb : β ∈ Icc 0 (π/2)) : tan (β/2) ∈ Icc 0 1 := by
  have h := pivot_tan_mono (left_mem_Icc.mpr pi_div_two_pos.le) hb hb.1
  have k := pivot_tan_mono hb (right_mem_Icc.mpr pi_div_two_pos.le) hb.2
  simp only [zero_div,tan_zero] at h
  change tan (β/2) ≤ tan (π/2/2) at k
  rw [show π/2/2 = π/4 by ring,tan_pi_div_four] at k
  exact ⟨h,k⟩

theorem profile_at_join (hs : 0 ≤ s) (hc : 0 < cos (β/2)) (hx : |x| = s*sin (β/2)) :
    profile s β x = (s - sin (β/2)*|x|)/cos (β/2) := by
  have h : s^2-x^2 = (s*cos (β/2))^2 := by
    rw [← sq_abs x,hx,mul_pow,mul_pow]
    linarith only [congrArg (fun t => s^2*t) (sin_sq_add_cos_sq (β/2))]
  rw [profile_arc hx.le,h,sqrt_sq (mul_nonneg hs hc.le),hx,eq_div_iff hc.ne']
  linarith only [congrArg (fun t => s*t) (sin_sq_add_cos_sq (β/2))]

theorem pivotHeight_ray (hs : 0 ≤ s) (hc : 0 < cos (β/2)) (hx : s*sin (β/2) ≤ |x|) :
    pivotHeight s T β x = tan (β/2) * Pivot.room T x := by
  have he : profile s β x = (s - sin (β/2)*|x|)/cos (β/2) :=
    hx.eq_or_lt.elim (fun h => profile_at_join hs hc h.symm) profile_tail
  rw [pivotHeight,he,tan_eq_sin_div_cos,Pivot.room]
  field_simp
  ring

theorem pivotHeight_tail (hs : 0 ≤ s) (hb : β ∈ Icc 0 (π/2)) (hx : s ≤ |x|) :
    pivotHeight s T β x = tan (β/2) * Pivot.room T x :=
  pivotHeight_ray hs (pivot_cos_pos hb) ((mul_le_of_le_one_right hs (sin_le_one _)).trans hx)

theorem pivotHeight_zero (hs : 0 ≤ s) (T x : ℝ) : pivotHeight s T 0 x = 0 := by
  rw [pivotHeight_ray hs (pivot_cos_pos (left_mem_Icc.mpr pi_div_two_pos.le))
      (by simp [abs_nonneg]),zero_div,tan_zero,zero_mul]

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
