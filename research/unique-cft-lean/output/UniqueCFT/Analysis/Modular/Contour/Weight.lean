module

public import UniqueCFT.Analysis.Modular.Contour.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A Gaussian majorant valid on the entire strip. Only the oscillatory
parameter contributes to the exponential cost in the imaginary direction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Contour

open Complex MeasureTheory
open scoped Real

variable {z w : ℂ} {r : ℝ}

theorem differentiable_phi (z : ℂ) : Differentiable ℂ (phi z) := by
  unfold phi
  fun_prop

theorem continuous_weight (z : ℂ) : Continuous (weight z) := by
  unfold weight phi
  fun_prop

/-- A bound uniform over the strip and over the real part of the parameter. -/
theorem phi_bound (hz : |z.re| ≤ r) (hw : |w.im| ≤ π) :
    ‖phi z w‖ ≤ Real.exp (π ^ 2 + r ^ 2 / 2) * Real.exp (π * |z.im|) *
      Real.exp (-(1 / 2) * w.re ^ 2) := by
  rw [phi, Complex.norm_exp, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hr : z.re ^ 2 ≤ r ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hi : w.im ^ 2 ≤ π ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hw 2
  have hm : w.im * z.im ≤ π * |z.im| := (le_abs_self (w.im * z.im)).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hw (abs_nonneg _))
  simp only [sq, sub_re, neg_re, mul_re]
  nlinarith only [hr, hi, hm, sq_nonneg (w.re + z.re)]

theorem phi_uniform (hz : |z.re| ≤ r) (hw : |w.im| ≤ π) :
    ‖phi z w‖ ≤ Real.exp (π ^ 2 + r ^ 2 / 2) * Real.exp (π * |z.im|) :=
  (phi_bound hz hw).trans (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg w.re])))

theorem weight_bound (hz : |z.re| ≤ r) (u : ℝ) :
    ‖weight z u‖ ≤ Real.exp (π ^ 2 + r ^ 2 / 2) / π * Real.exp (π * |z.im|) *
      Real.exp (-(1 / 2) * u ^ 2) := by
  have hp := phi_bound (w := u + π * I) hz (by simp [abs_of_pos Real.pi_pos])
  have hm := phi_bound (w := u - π * I) hz (by simp [abs_of_pos Real.pi_pos])
  simp only [add_re, sub_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, sub_zero] at hp hm
  rw [weight, norm_div, norm_mul, Complex.norm_ofNat, norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  refine (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add hp hm))
    (by positivity)).trans_eq ?_
  ring

private theorem majorant_integrable (r : ℝ) (z : ℂ) :
    Integrable (fun u : ℝ => Real.exp (π ^ 2 + r ^ 2 / 2) / π * Real.exp (π * |z.im|) *
      Real.exp (-(1 / 2) * u ^ 2)) :=
  (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _

theorem weight_integrable (z : ℂ) : Integrable (weight z) :=
  (majorant_integrable |z.re| z).mono' (continuous_weight z).aestronglyMeasurable
    (Filter.Eventually.of_forall (weight_bound le_rfl))

theorem weight_cost (r : ℝ) (_hr : 0 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.re| ≤ r →
      (∫ u : ℝ, ‖weight z u‖) ≤ C * Real.exp (π * |z.im|) := by
  refine ⟨Real.exp (π ^ 2 + r ^ 2 / 2) / π * Real.sqrt (π / (1 / 2)), by positivity, ?_⟩
  intro z hz
  refine (integral_mono (weight_integrable z).norm (majorant_integrable r z)
    (weight_bound hz)).trans_eq ?_
  rw [integral_const_mul, integral_gaussian]
  ring

end UniqueCFT.Modular.Contour
end
