module

public import UniqueCFT.Entropy.Loop.Aperture
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Change from the polar radius of an entry point to its angle on
the moving cap. The radial Jacobian cancels the denominator of the
radius derivative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Real Set MeasureTheory

def capRadius (d r φ : ℝ) := √(d ^ 2 + r ^ 2 + 2 * d * r * cos φ)

variable {d r φ : ℝ}

theorem Gap.radius_positive (h : Gap d r) (φ : ℝ) :
    0 < d ^ 2 + r ^ 2 + 2 * d * r * cos φ := by
  linarith only [sq_pos_of_pos h.inner_pos,
    mul_le_mul_of_nonneg_left (neg_one_le_cos φ) (mul_pos (mul_pos two_pos h.large) h.pos).le]

theorem Gap.cap_pos (h : Gap d r) (φ : ℝ) : 0 < capRadius d r φ :=
  sqrt_pos.mpr (h.radius_positive φ)

theorem Gap.cap_sq (h : Gap d r) (φ : ℝ) :
    capRadius d r φ ^ 2 = d ^ 2 + r ^ 2 + 2 * d * r * cos φ :=
  sq_sqrt (h.radius_positive φ).le

theorem Gap.cap_zero (h : Gap d r) : capRadius d r 0 = d + r := by
  apply (sq_eq_sq₀ (h.cap_pos 0).le (add_pos h.large h.pos).le).mp
  rw [h.cap_sq, cos_zero]
  ring

theorem Gap.cap_pi (h : Gap d r) : capRadius d r π = d - r := by
  apply (sq_eq_sq₀ (h.cap_pos π).le h.inner_pos.le).mp
  rw [h.cap_sq, cos_pi]
  ring

theorem Gap.cap_mem (h : Gap d r) (hφ : φ ∈ Ioo 0 π) : capRadius d r φ ∈ radial d r := by
  have he := mul_pos (mul_pos two_pos h.large) h.pos
  have hp := (h.cap_pos φ).le
  have hl := cos_lt_cos_of_nonneg_of_le_pi hφ.1.le le_rfl hφ.2
  have hr := cos_lt_cos_of_nonneg_of_le_pi le_rfl hφ.2.le hφ.1
  rw [cos_pi] at hl
  rw [cos_zero] at hr
  rw [radial, mem_Ioo, ← sq_lt_sq₀ h.inner_pos.le hp, ← sq_lt_sq₀ hp
    (add_pos h.large h.pos).le, h.cap_sq]
  exact ⟨by linarith only [mul_lt_mul_of_pos_left hl he],
    by linarith only [mul_lt_mul_of_pos_left hr he]⟩

theorem Gap.cap_deriv (h : Gap d r) (φ : ℝ) :
    HasDerivAt (capRadius d r) (-(d * r) * sin φ / capRadius d r φ) φ := by
  have ht := (((hasDerivAt_cos φ).const_mul (2 * d * r)).const_add
    (d ^ 2 + r ^ 2)).sqrt (h.radius_positive φ).ne'
  unfold capRadius
  convert ht using 1
  ring

/-- The exact angular weight is d r sin φ. This substitution does
not need differentiability of the pressure profile. -/
theorem Gap.radial_integral (h : Gap d r) (f : ℝ → ℝ) :
    (∫ ρ in radial d r, ρ * f ρ) = d * r * ∫ φ in (0 : ℝ)..π, sin φ * f (capRadius d r φ) := by
  have hc : Continuous (capRadius d r) := by unfold capRadius; fun_prop
  have ht := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := 0) (b := π) (g := fun ρ => ρ * f ρ) hc.continuousOn (fun z _ => h.cap_deriv z) (by
      rw [min_eq_left pi_pos.le, max_eq_right pi_pos.le]
      intro z hz
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_pos h.large h.pos).le)
        (sin_nonneg_of_nonneg_of_le_pi hz.1.le hz.2.le)) (h.cap_pos z).le)
  have he (φ : ℝ) : (capRadius d r φ * f (capRadius d r φ)) *
      (-(d * r) * sin φ / capRadius d r φ) = -(d * r) * (sin φ * f (capRadius d r φ)) := by
    have hp := (h.cap_pos φ).ne'
    field_simp
  simp only [Function.comp_apply, he, h.cap_zero, h.cap_pi] at ht
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_symm (d - r) (d + r),
    intervalIntegral.integral_of_le (by linarith [h.pos] : d - r ≤ d + r)] at ht
  rw [radial, setIntegral_congr_set Ioo_ae_eq_Ioc]
  linarith only [ht]

end UniqueCFT.Entropy.Sweep.ArcLoop
end
