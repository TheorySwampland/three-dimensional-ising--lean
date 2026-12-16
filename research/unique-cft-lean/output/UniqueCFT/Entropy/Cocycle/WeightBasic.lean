module

public import UniqueCFT.Entropy.Cocycle.Multiplier
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Positivity

/-! A universal positive weight in modular time. The Fourier multiplier
and the Jacobian are kept separate to avoid any choice of value at zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Cocycle

open MeasureTheory Filter FourierTransform
open scoped ENNReal

/-- The squared logistic multiplier with the change of time variable. -/
def weight (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (|rate⁻¹| * ‖multiplier (rate⁻¹ * s)‖ ^ 2)

theorem weight_measurable : Measurable weight :=
  (measurable_const.mul
    ((multiplier_measurable.comp (measurable_const.mul measurable_id)).norm.pow_const 2)).ennreal_ofReal

theorem weight_pos_of_ne {s : ℝ} (hs : s ≠ 0) : 0 < weight s :=
  ENNReal.ofReal_pos.mpr (mul_pos (abs_pos.mpr (inv_ne_zero rate_ne_zero))
    (pow_pos (norm_pos_iff.mpr (multiplier_ne_zero (mul_ne_zero
      (inv_ne_zero rate_ne_zero) hs))) _))

theorem weight_pos : ∀ᵐ s : ℝ, 0 < weight s :=
  (volume.ae_ne (0 : ℝ)).mono fun _ h => weight_pos_of_ne h

theorem weight_lt_top (s : ℝ) : weight s < ⊤ := ENNReal.ofReal_lt_top

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {f : ℝ → H} {d : ℝ → ℝ}

/-- Transfer a factored Fourier transform to a weighted modular-time integral. -/
theorem weighted_plancherel (hc : Continuous f) (hi : Integrable f) (ht : Integrable (𝓕 f))
    (hd : ∀ s, 0 ≤ d s)
    (hf : ∀ t : ℝ, t ≠ 0 → ‖𝓕 f t‖ = ‖multiplier t‖ * d (rate * t)) :
    (∫⁻ s, weight s * ENNReal.ofReal (d s) ^ 2) =
      ENNReal.ofReal (∫ u, ‖f u‖ ^ 2) := by
  have hn := inv_ne_zero rate_ne_zero
  have hu := (integrable_comp_mul_left_iff _ hn).mpr (transform_sq_integrable hi ht)
  calc
    _ = ∫⁻ s, ENNReal.ofReal (|rate⁻¹| * ‖𝓕 f (rate⁻¹ * s)‖ ^ 2) := by
      refine lintegral_congr_ae ((volume.ae_ne (0 : ℝ)).mono fun s hs => ?_)
      simp only [weight, hf _ (mul_ne_zero hn hs), mul_inv_cancel_left₀ rate_ne_zero,
        mul_pow, mul_assoc, ENNReal.ofReal_mul (abs_nonneg _),
        ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (hd _)]
    _ = ENNReal.ofReal (∫ u, ‖f u‖ ^ 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hu.const_mul |rate⁻¹|)
          (Eventually.of_forall fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)),
        integral_const_mul, Measure.integral_comp_mul_left (fun t => ‖𝓕 f t‖ ^ 2),
        smul_eq_mul, ← mul_assoc, inv_inv, ← abs_mul, inv_mul_cancel₀ rate_ne_zero,
        abs_one, one_mul, integral_transform_sq hc hi ht]

end UniqueCFT.Entropy.Cocycle
end
