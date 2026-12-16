module

public import UniqueCFT.Entropy.Cocycle.Regularity
public import UniqueCFT.Entropy.Phase.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common nonzero factor for all spectral translations.
The sign and scale convert the Fourier variable to modular time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Cocycle

open MeasureTheory FourierTransform Filter PulseWord.Algebra.Spectrum
open scoped Real

/-- Modular time corresponding to Fourier frequency one. -/
def rate : ℝ := -(4 * π ^ 2)

theorem rate_ne_zero : rate ≠ 0 := neg_ne_zero.mpr (by positivity)

/-- At nonzero frequency this multiplier converts the oscillatory
spectral difference to the Fourier transform of the resolvent difference. -/
def multiplier (t : ℝ) : ℂ :=
  𝓕 (fun u => (density u : ℂ)) t / (2 * π * Complex.I * t)

theorem multiplier_ne_zero {t : ℝ} (ht : t ≠ 0) : multiplier t ≠ 0 :=
  div_ne_zero (fourier_density_ne_zero t)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr ht))

theorem multiplier_measurable : Measurable multiplier := by
  have hi : Integrable (fun u => (density u : ℂ)) := density_integrable.ofReal
  exact (continuous_transform hi).measurable.div (by fun_prop)

theorem phase_factor (a t : ℝ) :
    Complex.exp (((-2 * π * (a * t) : ℝ) : ℂ) * Complex.I) = wave (rate * t) (Real.exp a) := by
  rw [wave, Real.log_exp, mul_comm Complex.I, rate]
  congr 2
  push_cast
  field_simp
  ring

theorem transform_translate (a t : ℝ) (f : ℝ → ℂ) :
    𝓕 (fun u => f (u - a)) t = wave (rate * t) (Real.exp a) * 𝓕 f t := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_add_right_eq_self _ a,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [smul_eq_mul, add_sub_cancel_right, Real.inner_apply]
  rw [← phase_factor, ← mul_assoc (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem transform_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℝ → E} (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    𝓕 (fun u => f u - g u) t = 𝓕 f t - 𝓕 g t := by
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq,
    ← integral_sub ((Real.fourierIntegral_convergent_iff t).mpr hf)
      ((Real.fourierIntegral_convergent_iff t).mpr hg)]
  simp only [smul_sub]

theorem fourier_test (a : ℝ) {t : ℝ} (ht : t ≠ 0) :
    𝓕 (test a) t = multiplier t * (wave (rate * t) (Real.exp a) - 1) := by
  have hi : Integrable (fun u => (density u : ℂ)) := density_integrable.ofReal
  have he := congrFun (Real.fourier_deriv (test_integrable a)
    ((test_contDiff a).differentiable (by decide)) (deriv_test_integrable a)) t
  rw [test_deriv, transform_sub (hi.comp_sub_right a) hi,
    transform_translate a t (fun u => (density u : ℂ))] at he
  simp only [smul_eq_mul] at he
  have hn : 2 * (π : ℂ) * Complex.I * t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr ht)
  rw [multiplier, div_mul_eq_mul_div, eq_div_iff hn, mul_comm, ← he]
  ring

end UniqueCFT.Entropy.Cocycle
end
