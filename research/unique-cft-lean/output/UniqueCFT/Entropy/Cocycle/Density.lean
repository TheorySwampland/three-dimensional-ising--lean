module

public import UniqueCFT.Entropy.Cocycle.Logistic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The transform of the logistic density is a beta integral.
Nonvanishing follows from the gamma product in the open right half-plane. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Cocycle

open MeasureTheory Filter Set FourierTransform
open scoped Real
open Real (sigmoid sigmoid_pos sigmoid_lt_one hasDerivAt_sigmoid)

/-- The derivative of the sigmoid. -/
def density (x : ℝ) := sigmoid x * (1 - sigmoid x)

theorem density_pos (x : ℝ) : 0 < density x :=
  mul_pos (sigmoid_pos x) (sub_pos.mpr (sigmoid_lt_one x))

theorem density_integrable : Integrable density := by
  have h := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    (s := univ) (f' := density) MeasurableSet.univ
    (fun x _ => (hasDerivAt_sigmoid x).hasDerivWithinAt)
    (Real.sigmoid_monotone.monotoneOn univ) (fun _ => (1 : ℝ))
  rw [image_univ, Real.range_sigmoid] at h
  simpa only [smul_eq_mul, mul_one, integrableOn_univ] using
    h.mp (integrableOn_const measure_Ioo_lt_top.ne)

private theorem log_odds (u : ℝ) : Real.log (sigmoid u) - Real.log (1 - sigmoid u) = u := by
  rw [← Real.sigmoid_neg, ← Real.sigmoid_mul_rexp_neg,
    Real.log_mul (sigmoid_pos _).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

private theorem beta_char (t u : ℝ) :
    (sigmoid u : ℂ) ^ (((1 : ℂ) - 2 * π * Complex.I * t) - 1) *
    (1 - (sigmoid u : ℂ)) ^ (((1 : ℂ) + 2 * π * Complex.I * t) - 1) =
    Complex.exp (((-2 * π * inner ℝ u t : ℝ) : ℂ) * Complex.I) := by
  have hp := sigmoid_pos u
  have hq := sub_pos.mpr (sigmoid_lt_one u)
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne'),
    ← Complex.ofReal_log hp.le, ← Complex.ofReal_log hq.le, ← Complex.exp_add,
    Real.inner_apply]
  congr 1
  push_cast
  have h : (Real.log (sigmoid u) : ℂ) - (Real.log (1 - sigmoid u) : ℂ) = u := by
    rw [← Complex.ofReal_sub, log_odds]
  linear_combination (-2 * (π : ℂ) * Complex.I * t) * h

theorem fourier_density (t : ℝ) : 𝓕 (fun u => (density u : ℂ)) t =
    Complex.betaIntegral (1 - 2 * π * Complex.I * t) (1 + 2 * π * Complex.I * t) := by
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← Real.range_sigmoid, ← image_univ, Real.fourier_eq']
  rw [integral_image_eq_integral_deriv_smul_of_monotoneOn
    (f' := density) MeasurableSet.univ
    (fun x _ => (hasDerivAt_sigmoid x).hasDerivWithinAt) (Real.sigmoid_monotone.monotoneOn univ),
    setIntegral_univ]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [beta_char, Complex.real_smul, smul_eq_mul]
  exact mul_comm _ _

theorem fourier_density_ne_zero (t : ℝ) : 𝓕 (fun u => (density u : ℂ)) t ≠ 0 := by
  have h₁ : 0 < (1 - 2 * (π : ℂ) * Complex.I * t).re := by simp [Complex.mul_re]
  have h₂ : 0 < (1 + 2 * (π : ℂ) * Complex.I * t).re := by simp [Complex.mul_re]
  rw [fourier_density, Complex.betaIntegral_eq_Gamma_mul_div _ _ h₁ h₂]
  exact div_ne_zero (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos h₁)
    (Complex.Gamma_ne_zero_of_re_pos h₂))
    (Complex.Gamma_ne_zero_of_re_pos (by rw [Complex.add_re]; exact add_pos h₁ h₂))

end UniqueCFT.Entropy.Cocycle
end
