module

public import UniqueCFT.Entropy.Loop.Corner.Strip
public import UniqueCFT.Entropy.Loop.Corner.Rigid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Coordinates centered at the circle with horizontal interior
bisector. The two tangent rays are attached at opposite vertical
offsets. Zero radius gives a sharp wedge in the same chart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Real Set MeasureTheory

def turn (β : ℝ) := Circle.exp (π/2-β/2)

def align (s β : ℝ) (z : ℂ) := rotation (turn β) (z - diskCenter s)

def depth (s β y : ℝ) := cos (β/2)*abscissa s β y + sin (β/2)*(y-s)

def profile (s β y : ℝ) :=
  if |y| ≤ s*sin (β/2) then √(s^2-y^2) else (s - sin (β/2)*|y|)/cos (β/2)

def graph (s β : ℝ) := {z : ℂ | -profile s β (-z.im) < z.re}

theorem align_re (s β : ℝ) (z : ℂ) :
    (align s β z).re = sin (β/2)*z.re - cos (β/2)*(z.im + s) := by
  simp only [align,turn,diskCenter,Complex.sub_re,Complex.sub_im,sub_zero,sub_neg_eq_add,
    rotation_apply,Circle.coe_exp,Complex.mul_re,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,cos_pi_div_two_sub,sin_pi_div_two_sub]

theorem align_im (s β : ℝ) (z : ℂ) :
    (align s β z).im = cos (β/2)*z.re + sin (β/2)*(z.im + s) := by
  simp only [align,turn,diskCenter,Complex.sub_re,Complex.sub_im,sub_zero,sub_neg_eq_add,
    rotation_apply,Circle.coe_exp,Complex.mul_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,cos_pi_div_two_sub,sin_pi_div_two_sub,add_comm]

theorem measurable_profile (s β : ℝ) : Measurable (profile s β) := by
  unfold profile
  exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) (by fun_prop)
    (by fun_prop)

theorem measurable_depth (s β : ℝ) : Measurable (depth s β) :=
  (measurable_const.mul (measurable_abscissa measurable_const measurable_const measurable_id')).add
    (measurable_const.mul (measurable_id'.sub measurable_const))

theorem measurable_graph (s β : ℝ) : MeasurableSet (graph s β) :=
  measurableSet_lt ((measurable_profile s β).comp Complex.measurable_im.neg).neg Complex.measurable_re

variable {s β y : ℝ}

theorem half_angle (hb : β ∈ Ioo 0 (π/2)) : β/2 ∈ Ioo 0 (π/2) :=
  ⟨half_pos hb.1,(half_lt_self hb.1).trans hb.2⟩

theorem half_cos_pos (hb : β ∈ Ioo 0 (π/2)) : 0 < cos (β/2) :=
  cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans (half_pos hb.1),(half_angle hb).2⟩

theorem half_sin_pos (hb : β ∈ Ioo 0 (π/2)) : 0 < sin (β/2) :=
  sin_pos_of_pos_of_lt_pi (half_pos hb.1) ((half_angle hb).2.trans (half_lt_self pi_pos))

theorem half_tan_pos (hb : β ∈ Ioo 0 (π/2)) : 0 < tan (β/2) :=
  tan_pos_of_pos_of_lt_pi_div_two (half_pos hb.1) (half_angle hb).2

theorem corner_angle (hb : β ∈ Ioo 0 (π/2)) : β ∈ Ioo 0 π :=
  ⟨hb.1,hb.2.trans (half_lt_self pi_pos)⟩

theorem profile_even (s β y : ℝ) : profile s β (-y) = profile s β y := by
  simp only [profile,abs_neg,neg_sq]

theorem profile_arc (hy : |y| ≤ s*sin (β/2)) :
    profile s β y = √(s^2-y^2) := ite_eq_left hy

theorem profile_tail (hy : s*sin (β/2) < |y|) :
    profile s β y = (s - sin (β/2)*|y|)/cos (β/2) := ite_eq_right hy.not_ge

theorem profile_radicand (hs : 0 ≤ s) (hy : |y| ≤ s*sin (β/2)) :
    0 ≤ s^2 - y^2 := by
  have hr := mul_le_of_le_one_right hs (sin_le_one (β/2))
  exact sub_nonneg.mpr (sq_le_sq.mpr ((hy.trans hr).trans (le_abs_self _)))

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
