module

public import UniqueCFT.Entropy.Loop.Fillet.Axis
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The continuing ray has constant height in the rotated frame. The
same trigonometric identities also give monotonicity of every support
line up to the final angle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Real Set

variable {s u β y : ℝ}

theorem tan_half_pos (hb : β ∈ Ioc 0 (1/2:ℝ)) : 0 < tan (β/2) :=
  tan_pos_of_pos_of_lt_pi_div_two (half_pos hb.1) (by linarith only [axis_angle_pi hb])

theorem cos_half_ratio (hb : β ∈ Ioc 0 (1/2:ℝ)) :
    cos β = (1 - tan (β/2)^2) / (1 + tan (β/2)^2) :=
  cos_eq_two_mul_tan_half_div_one_sub_tan_half_sq β
    (ne_of_gt (by linarith only [axis_angle_cos hb]))

theorem rise_tangent (s : ℝ) (hb : β ∈ Ioc 0 (1/2:ℝ)) :
    rise s β = (2*s-rise s β)*tan (β/2)^2 := by
  rw [rise,cos_half_ratio hb]
  field_simp
  ring

theorem tangent_sine (s y : ℝ) (hb : β ∈ Ioc 0 (1/2:ℝ)) :
    sin β * tangent (2*s-y) (tan (β/2)) y = cos β*y + rise s β := by
  have ht := tan_half_pos hb
  rw [tangent,rise,cos_half_ratio hb,sin_eq_two_mul_tan_half_div_one_add_tan_half_sq]
  field_simp
  ring

theorem abscissa_tail (s : ℝ) (hb : β ∈ Ioc 0 (1/2:ℝ)) (hy : rise s β < y) :
    sin β * abscissa s β y = cos β*y + rise s β := by
  have ht : (2*s-y)*tan (β/2)^2 < y := calc
    _ ≤ (2*s-rise s β)*tan (β/2)^2 := mul_le_mul_of_nonneg_right
      (sub_le_sub_left hy.le _) (sq_nonneg _)
    _ < y := (rise_tangent s hb).symm.trans_lt hy
  rw [abscissa,reach,ite_eq_right (not_le.mpr ht),tangent_sine s y hb]

theorem across_tail (s : ℝ) (hb : β ∈ Ioc 0 (1/2:ℝ)) (hy : rise s β < y) :
    across β (point s β y) = s*sin β + (y-rise s β)/sin β := by
  have h := abscissa_tail s hb hy
  have hx := axis_angle_sin hb
  simp only [across,point,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_im,Complex.I_re,Complex.add_im,Complex.mul_im,mul_zero,mul_one,
    add_zero,zero_add,sub_zero]
  apply mul_left_cancel₀ hx.ne'
  rw [mul_add,mul_left_comm (sin β) (cos β),h,mul_add (sin β),mul_div_cancel₀ _ hx.ne',rise]
  linarith only [congrArg (fun x => s*x) (sin_sq_add_cos_sq β),
    congrArg (fun x => y*x) (sin_sq_add_cos_sq β)]

theorem upward_tail (s : ℝ) (hb : β ∈ Ioc 0 (1/2:ℝ)) (hy : rise s β < y) :
    upward β (point s β y) = -rise s β := by
  simp only [upward,point,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_im,Complex.I_re,Complex.add_im,Complex.mul_im,mul_zero,mul_one,
    add_zero,zero_add,sub_zero]
  rw [abscissa_tail s hb hy]
  ring

theorem move_tail (s : ℝ) (hb : β ∈ Ioc 0 (1/2:ℝ)) (hy : rise s β < y) (u : ℝ) :
    move u β (-point s β y) =
      Complex.mk (-(s+u)*sin β - (y-rise s β)/sin β) (depth s u β) := by
  apply Complex.ext
  · have he : across β (-point s β y) = -across β (point s β y) := by
      simp only [across,Complex.neg_re,Complex.neg_im]; ring
    rw [move_re,he,across_tail s hb hy]
    dsimp only
    ring
  · have he : upward β (-point s β y) = -upward β (point s β y) := by
      simp only [upward,Complex.neg_re,Complex.neg_im]; ring
    rw [move_im,he,upward_tail s hb hy]
    dsimp only [depth,rise]
    ring

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
