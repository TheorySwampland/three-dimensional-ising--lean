module

public import UniqueCFT.Entropy.Loop.Turn.Arm
public import UniqueCFT.Entropy.Loop.Turn.Grade
public import UniqueCFT.Entropy.Repair.Motion
import Mathlib.Tactic.Linarith

/-! In the indicated cone the opposite shoulder is absent. A common
rotation of the whole conditioning regions leaves the force increment
unchanged even though the remote parts differ. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Turn

open Real Set TwoSided

variable {s t β x y u : ℝ}

theorem AtAngle.abscissa_nonneg (h : AtAngle s t β) (hu : 0 < u) (hy : 0 ≤ y) :
    0 ≤ abscissa u β y := by
  have hb : β/2 ∈ Ioo (-(π/2)) (π/2) :=
    ⟨by linarith only [h.beta.1,pi_pos],by linarith only [h.beta.2]⟩
  have hp := tan_pos_of_pos_of_lt_pi_div_two (half_pos h.beta.1) hb.2
  have ht : tan (β/2) ≤ 1 := by
    rw [← tan_pi_div_four]
    exact strictMonoOn_tan.monotoneOn hb
      ⟨by linarith only [pi_pos],by linarith only [pi_pos]⟩
      (by linarith only [h.2.1,h.2.2.2,two_le_pi])
  unfold abscissa reach
  split
  · exact sqrt_nonneg _
  unfold tangent
  apply div_nonneg _ (mul_pos two_pos hp).le
  have hh : tan (β/2)^2 ≤ 1 := by simpa using pow_le_pow_left₀ hp.le ht 2
  linarith only [mul_le_of_le_one_right hy hh,mul_nonneg hu.le (sq_nonneg (tan (β/2)))]

theorem rotated_re_neg (h : AtAngle s t β) (hx : 0 < x) (hy : -x < y) :
    (rotation (Circle.exp (-t)) (Complex.mk (-x) (-y))).re < 0 := by
  have hc := h.cos_add (left_mem_Icc.mpr h.beta.1.le)
  have hs := h.sine_le (left_mem_Icc.mpr h.beta.1.le)
  rw [add_zero] at hc hs
  simp only [rotation_apply,Circle.coe_exp,Complex.mul_re,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,sin_neg,cos_neg]
  linarith only [mul_pos hc hx,mul_le_mul_of_nonneg_right hs.2 hx.le,
    mul_le_mul_of_nonneg_left hy.le hs.1]

theorem joint_iff (h : AtAngle s t β) (hu : 0 < u) (hx : 0 < x) (hy : -x < y) :
    rotation (Circle.exp (-t)) (Complex.mk (-x) (-y)) ∈ joint s β u β ↔ graph s t β x < y := by
  rw [joint,mem_union,mem_left h hx.le y]
  refine or_iff_left ?_
  intro hz
  exact (rotated_re_neg h hx hy).not_ge ((h.abscissa_nonneg hu hz.1).trans hz.2.le)

theorem rotated_pressure (S : Finset Site → ℝ) (A : Set ℂ) (s t β y : ℝ) :
    pressure S (rotation (Circle.exp (-t)) ⁻¹' A) (-(arm s t β y)) =
      pressure S A (-point s β y) := by
  have he := pressure_motion (A := rotation (Circle.exp (-t)) ⁻¹' A) (B := A)
    S (Circle.exp (-t)) 0 (fun w => by rw [add_zero]; rfl) (-(arm s t β y))
  rw [add_zero,show rotation (Circle.exp (-t)) (-(arm s t β y)) = -point s β y from
    arm_rotate s t β y] at he
  exact he.symm

theorem rotated_difference (S : Finset Site → ℝ) (s t β u y : ℝ) :
    pressure S (rotation (Circle.exp (-t)) ⁻¹' left s β) (-(arm s t β y)) -
      pressure S (rotation (Circle.exp (-t)) ⁻¹' joint s β u β) (-(arm s t β y)) =
        fromLeft S s β u β y := by
  rw [rotated_pressure,rotated_pressure,fromLeft]

end UniqueCFT.Entropy.Sweep.Shoulder.Turn
end
