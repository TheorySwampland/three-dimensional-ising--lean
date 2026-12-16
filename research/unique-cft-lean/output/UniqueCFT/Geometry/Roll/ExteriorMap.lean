module

public import UniqueCFT.Geometry.Roll.Exterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Real disk automorphisms. Keeping the denominator squared visible
gives polynomial tests for both the unit circle and the swept disks. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Set Metric

variable {x : ℝ} {z : ℂ}

def den (x : ℝ) (z : ℂ) : ℝ := ‖1+(x:ℂ)*z‖^2

theorem g_den (h : |x| * ‖z‖ < 1) : (1+x*z : ℂ) ≠ 0 := by
  intro he
  have hn := congrArg norm (eq_neg_of_add_eq_zero_right he)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_neg,norm_one] at hn
  exact h.ne hn

theorem den_pos (h : (1+x*z : ℂ) ≠ 0) : 0 < den x z :=
  sq_pos_of_pos (norm_pos_iff.mpr h)

theorem den_formula (x : ℝ) (z : ℂ) : den x z = 1 + 2*x*z.re + x^2*‖z‖^2 := by
  simp only [den,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem g_continuousAt (h : (1+x*z : ℂ) ≠ 0) : ContinuousAt (g x) z :=
  (continuousAt_id.add continuousAt_const).div
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) h

theorem g_mul (h : (1+x*z : ℂ) ≠ 0) : g x z * (1+x*z) = z+x :=
  div_mul_cancel₀ _ h

theorem g_re (h : (1+x*z : ℂ) ≠ 0) :
    (g x z).re * den x z = (1+x^2)*z.re+x*(1+‖z‖^2) := by
  have h₁ := congrArg Complex.re (g_mul h)
  have h₂ := congrArg Complex.im (g_mul h)
  simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im] at h₁ h₂
  rw [den_formula,Complex.sq_norm,Complex.normSq_apply]
  linarith only [congrArg (fun v => v*(1+x*z.re)) h₁,congrArg (fun v => v*x*z.im) h₂]

theorem g_im (h : (1+x*z : ℂ) ≠ 0) :
    (g x z).im * den x z = (1-x^2)*z.im := by
  have h₁ := congrArg Complex.re (g_mul h)
  have h₂ := congrArg Complex.im (g_mul h)
  simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im] at h₁ h₂
  rw [den_formula,Complex.sq_norm,Complex.normSq_apply]
  linarith only [congrArg (fun v => v*x*z.im) h₁,congrArg (fun v => v*(1+x*z.re)) h₂]

theorem g_defect (h : (1+x*z : ℂ) ≠ 0) :
    (‖g x z‖^2-1)*den x z = (1-x^2)*(‖z‖^2-1) := by
  rw [sub_mul,one_mul,den,← mul_pow,← norm_mul,g_mul h]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem unit_gap (hx : |x| < 1) : 0 < 1-x^2 := by
  have he := pow_lt_pow_left₀ hx (abs_nonneg x) (show 2 ≠ 0 by decide)
  simpa only [sq_abs,one_pow,sub_pos] using he

theorem g_mem (hx : |x| < 1) (h : (1+x*z : ℂ) ≠ 0) : ‖g x z‖ < 1 ↔ ‖z‖ < 1 := by
  rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one,← sq_lt_sq₀ (norm_nonneg z) zero_le_one,
    one_pow,← sub_neg,← sub_neg (a := ‖z‖^2),← neg_pos,← mul_pos_iff_of_pos_right (den_pos h),
    neg_mul,g_defect h,← mul_neg,mul_pos_iff_of_pos_left (unit_gap hx),neg_pos]

theorem g_out (hx : |x| < 1) (h : (1+x*z : ℂ) ≠ 0) : 1 < ‖g x z‖ ↔ 1 < ‖z‖ := by
  rw [← sq_lt_sq₀ zero_le_one (norm_nonneg _),← sq_lt_sq₀ zero_le_one (norm_nonneg z),
    one_pow,← sub_pos,← sub_pos (a := ‖z‖^2),← mul_pos_iff_of_pos_right (den_pos h),
    g_defect h,mul_pos_iff_of_pos_left (unit_gap hx)]

theorem g_inv_den (hx : |x| < 1) (h : (1+x*z : ℂ) ≠ 0) :
    (1+(-x:ℝ)*g x z : ℂ) ≠ 0 := by
  have he : (1+(-x:ℝ)*g x z : ℂ)*(1+x*z) = ((1-x^2 : ℝ) : ℂ) := by
    rw [add_mul,one_mul,mul_assoc,g_mul h,Complex.ofReal_neg,Complex.ofReal_sub,
      Complex.ofReal_one,Complex.ofReal_pow]
    ring
  exact left_ne_zero_of_mul (he.symm ▸ Complex.ofReal_ne_zero.mpr (unit_gap hx).ne')

theorem g_inv (hx : |x| < 1) (h : (1+x*z : ℂ) ≠ 0) : g (-x) (g x z) = z := by
  apply mul_right_cancel₀ (g_inv_den hx h)
  rw [g_mul (g_inv_den hx h),Complex.ofReal_neg]
  linear_combination (norm := ring) g_mul h

end UniqueCFT.Geometry.Roll
end
