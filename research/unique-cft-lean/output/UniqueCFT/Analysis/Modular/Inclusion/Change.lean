module

public import UniqueCFT.Analysis.Modular.Borchers.Strip
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A branch-safe change of strip variable

Rotating 1−exp z by i places the image in the closed right half-plane.
Only z = 0 on the lower boundary needs to be omitted.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Inclusion

open Complex Borchers
open scoped Real

def rotated (z : ℂ) := (1-Complex.exp z) * I

def changeTime (z : ℂ) := (π : ℂ)/2 * I - Complex.log (rotated z)

theorem rotated_re (z : ℂ) : (rotated z).re = Real.exp z.re * Real.sin z.im := by
  simp [rotated, exp_im]

theorem rotated_nonneg {z : ℂ} (hz : z ∈ strip) : 0 ≤ (rotated z).re := by
  rw [rotated_re]
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hz.1 hz.2)

theorem rotated_slit {z : ℂ} (hz : z ∈ punctured) : rotated z ∈ slitPlane := by
  have hn : Complex.exp z ≠ 1 := by
    intro he
    have hlog := Complex.log_exp (show -π < z.im by linarith only [hz.1, Real.pi_pos]) hz.2.1
    rw [he, Complex.log_one] at hlog
    exact hz.2.2 hlog.symm
  have h : rotated z ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hn.symm) I_ne_zero
  apply mem_slitPlane_iff.mpr
  rcases (rotated_nonneg (punctured_le hz)).eq_or_lt with he | hp
  · exact Or.inr fun hi => h (Complex.ext he.symm hi)
  · exact Or.inl hp

theorem change_diff {z : ℂ} (hz : z ∈ punctured) : DifferentiableAt ℂ changeTime z := by
  have hd : Differentiable ℂ rotated := by unfold rotated; fun_prop
  exact differentiableAt_const _ |>.sub ((Complex.differentiableAt_log
    (rotated_slit hz)).comp z (hd z))

theorem change_im (z : ℂ) : (changeTime z).im = π/2 - (rotated z).arg := by
  simp [changeTime, log_im]

theorem change_closed {z : ℂ} (hz : z ∈ strip) : changeTime z ∈ strip := by
  have hh := abs_le.mp (abs_arg_le_pi_div_two_iff.mpr (rotated_nonneg hz))
  change 0 ≤ (changeTime z).im ∧ (changeTime z).im ≤ π
  rw [change_im]
  constructor <;> linarith only [hh.1, hh.2]

theorem change_open {z : ℂ} (hz : z ∈ interior) : changeTime z ∈ interior := by
  have hp : 0 < (rotated z).re := by
    rw [rotated_re]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)
  have hh := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp))
  change 0 < (changeTime z).im ∧ (changeTime z).im < π
  rw [change_im]
  constructor <;> linarith only [hh.1, hh.2]

theorem change_lower {t : ℝ} (ht : t < 0) :
    changeTime t = ((-Real.log (1-Real.exp t) : ℝ) : ℂ) := by
  have hp := sub_pos.mpr (Real.exp_lt_one_iff.mpr ht)
  rw [changeTime, rotated, ← ofReal_exp, ← ofReal_one, ← ofReal_sub,
    log_ofReal_mul hp I_ne_zero, log_I, ofReal_neg]
  ring

theorem change_right {t : ℝ} (ht : 0 < t) :
    changeTime t = ((-Real.log (Real.exp t-1) : ℝ) : ℂ) + π * I := by
  have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  rw [changeTime, rotated, ← ofReal_exp, ← ofReal_one, ← ofReal_sub,
    ← neg_sub (Real.exp t), ofReal_neg, neg_mul, ← mul_neg,
    log_ofReal_mul hp (neg_ne_zero.mpr I_ne_zero), log_neg_I, ofReal_neg]
  ring

theorem change_top (t : ℝ) :
    changeTime (t + π * I) = ((-Real.log (1+Real.exp t) : ℝ) : ℂ) := by
  have hp : 0 < 1 + Real.exp t := by positivity
  rw [changeTime, rotated, Complex.exp_add, exp_pi_mul_I, mul_neg_one, sub_neg_eq_add,
    ← ofReal_exp, ← ofReal_one, ← ofReal_add, log_ofReal_mul hp I_ne_zero, log_I, ofReal_neg]
  ring

end UniqueCFT.Modular.Inclusion
end
