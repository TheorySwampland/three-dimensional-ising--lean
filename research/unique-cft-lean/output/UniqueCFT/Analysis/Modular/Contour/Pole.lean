module

public import UniqueCFT.Analysis.Modular.Contour.Basic
public import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Subtracting the value at the unique pole leaves an analytic function
on the entire closed strip. Divided differences fix its value at zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Contour

open Complex
open scoped Real

variable {f : ℂ → ℂ} {w : ℂ}

theorem exp_ne_one (hw : |w.im| ≤ π) (hne : w ≠ 0) : exp w ≠ 1 := by
  intro he
  obtain ⟨hl, hu⟩ := abs_le.mp hw
  apply hne
  rcases le_total 0 w.im with h | h
  · exact exp_inj_of_neg_pi_lt_of_le_pi (by linarith [Real.pi_pos]) hu
      (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]) (he.trans exp_zero.symm)
  · apply neg_eq_zero.mp
    have h' : exp (-w) = exp 0 := by rw [exp_neg, he, exp_zero, inv_one]
    exact exp_inj_of_neg_pi_lt_of_le_pi (by rw [neg_im]; linarith [Real.pi_pos])
      (by rw [neg_im]; linarith) (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]) h'

/-- The pole-subtracted extension of the strip integrand. -/
def regular (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  dslope f 0 w / dslope exp 0 w * exp (w / 2)

theorem regular_eq (f : ℂ → ℂ) (hw : w ≠ 0) :
    regular f w = (f w - f 0) * (exp (w / 2) / (exp w - 1)) := by
  rw [regular, dslope_of_ne _ hw, dslope_of_ne _ hw, slope_def_field, slope_def_field,
    sub_zero, exp_zero, div_div_div_cancel_right₀ hw]
  ring

theorem regular_differentiable (hf : Differentiable ℂ f) (hw : |w.im| ≤ π) :
    DifferentiableAt ℂ (regular f) w := by
  have hd (g : ℂ → ℂ) (hg : Differentiable ℂ g) : Differentiable ℂ (dslope g 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
      hg.differentiableOn)
  have hne : dslope exp 0 w ≠ 0 := by
    by_cases h : w = 0
    · rw [h, dslope_same, Complex.deriv_exp, exp_zero]
      exact one_ne_zero
    rw [dslope_of_ne _ h, slope_def_field, exp_zero, sub_zero]
    exact div_ne_zero (sub_ne_zero.mpr (exp_ne_one hw h)) h
  exact ((hd f hf w).div (hd exp Complex.differentiable_exp w) hne).mul
    (by fun_prop : DifferentiableAt ℂ (fun v : ℂ => exp (v / 2)) w)

theorem regular_upper (f : ℂ → ℂ) (u : ℝ) :
    regular f (u + π * I) = -I * ((f (u + π * I) - f 0) * (k u : ℂ)) := by
  have hn : (u : ℂ) + π * I ≠ 0 := by
    intro h
    simpa [Real.pi_ne_zero] using congrArg Complex.im h
  rw [regular_eq f hn, show ((u : ℂ) + π * I) / 2 = u / 2 + π / 2 * I by ring,
    exp_add, exp_pi_div_two_mul_I, exp_add, exp_pi_mul_I, k]
  push_cast
  rw [show exp u * -1 - 1 = -(1 + exp u) by ring, div_neg]
  ring

theorem regular_lower (f : ℂ → ℂ) (u : ℝ) :
    regular f (u - π * I) = I * ((f (u - π * I) - f 0) * (k u : ℂ)) := by
  have hn : (u : ℂ) - π * I ≠ 0 := by
    intro h
    simpa [Real.pi_ne_zero] using congrArg Complex.im h
  rw [regular_eq f hn, show ((u : ℂ) - π * I) / 2 = u / 2 + -π / 2 * I by ring,
    exp_add, exp_neg_pi_div_two_mul_I, exp_sub, exp_pi_mul_I, k]
  push_cast
  rw [show exp u / -1 - 1 = -(1 + exp u) by ring, div_neg]
  ring

end UniqueCFT.Modular.Contour
end
