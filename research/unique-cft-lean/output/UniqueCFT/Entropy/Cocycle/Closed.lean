module

public import UniqueCFT.Entropy.Cocycle.Weight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Euler reflection identifies the universal weight explicitly.
The singular frequency has measure zero, and both formulas give zero
there under the convention for division by zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Cocycle

open Complex
open scoped Real ENNReal

theorem multiplier_eq (t : ℝ) :
    multiplier t = π / Complex.sin (π * (2 * π * I * t)) := by
  by_cases ht : t = 0
  · simp [multiplier, ht]
  let z : ℂ := 2 * π * I * t
  have hz : z ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) (ofReal_ne_zero.mpr ht)
  have h₁ : 0 < (1 - z).re := by simp [z, Complex.mul_re]
  have h₂ : 0 < (1 + z).re := by simp [z, Complex.mul_re]
  have hg : Gamma ((1 - z) + (1 + z)) = 1 := by
    rw [show 1 - z + (1 + z) = 1 + 1 by ring, Gamma_add_one _ one_ne_zero, Gamma_one, mul_one]
  rw [multiplier, fourier_density]
  change betaIntegral (1 - z) (1 + z) / z = π / Complex.sin (π * z)
  rw [betaIntegral_eq_Gamma_mul_div _ _ h₁ h₂, hg, div_one, add_comm 1 z,
    Gamma_add_one _ hz, mul_comm (Gamma (1 - z)) _, mul_assoc,
    Gamma_mul_Gamma_one_sub, mul_div_cancel_left₀ _ hz]

theorem multiplier_norm (s : ℝ) :
    ‖multiplier (rate⁻¹ * s)‖ = π / |Real.sinh (s / 2)| := by
  have he : (π : ℂ) * (2 * π * I * ((rate⁻¹ * s : ℝ) : ℂ)) = ((-(s / 2) : ℝ) : ℂ) * I := by
    have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [rate]
    push_cast
    field_simp
    ring
  rw [multiplier_eq, he, Complex.sin_mul_I, ← Complex.ofReal_sinh, norm_div,
    norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Real.sinh_neg, abs_neg]

/-- The squared multiplier in the normalized modular time variable. -/
theorem weight_eq (s : ℝ) : weight s = ENNReal.ofReal (1 / (4 * Real.sinh (s / 2) ^ 2)) := by
  rw [weight, multiplier_norm, rate, abs_inv, abs_neg, abs_of_pos (by positivity : 0 < 4 * π ^ 2),
    div_pow, sq_abs, ← mul_div_assoc, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity)]
  congr 1
  ring

end UniqueCFT.Entropy.Cocycle
end
