module

public import UniqueCFT.Analysis.Modular.Contour.Rectangle
public import UniqueCFT.Analysis.Modular.Contour.Weight
import Mathlib.Tactic.Ring

/-! Convolution against the real modular kernel recovers a shifted value
of the Gaussian. All integrals are absolutely convergent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Contour

open Complex MeasureTheory Filter
open scoped Real

/-- Translation puts the pole at any prescribed real point. -/
theorem integral_pair_shift {f : ℂ → ℂ} {M : ℝ} (hf : Differentiable ℂ f)
    (hb : ∀ z : ℂ, |z.im| ≤ π → ‖f z‖ ≤ M) (x : ℝ) :
    (∫ u : ℝ, (f (u + π * I) + f (u - π * I)) * (k (u + x) : ℂ)) = 2 * π * f (-x) := by
  have h := integral_pair (f := fun v : ℂ => f (v - x)) (M := M)
    (hf.comp (differentiable_id.sub_const _)) (fun w hw => hb _ (by simpa using hw))
  rw [← integral_add_right_eq_self _ x] at h
  simpa only [ofReal_add, zero_sub, show ∀ a : ℂ, a + x + π * I - x = a + π * I by
    intro a; ring, show ∀ a : ℂ, a + x - π * I - x = a - π * I by intro a; ring] using h

theorem weight_mul_k_integrable (z : ℂ) (x : ℝ) :
    Integrable (fun u : ℝ => weight z u * (k (u + x) : ℂ)) := by
  refine ((weight_integrable z).norm.mul_const (1 / 2)).mono'
    ((continuous_weight z).mul (continuous_ofReal.comp (continuous_k.comp
      (continuous_id.add continuous_const)))).aestronglyMeasurable ?_
  refine Eventually.of_forall fun u => ?_
  simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (k_pos _)]
  exact mul_le_mul_of_nonneg_left (k_le_half _) (norm_nonneg _)

/-- The two boundary traces recover the Gaussian at the reflected point. -/
theorem integral_weight (z : ℂ) (x : ℝ) :
    (∫ u : ℝ, weight z u * (k (u + x) : ℂ)) = phi z (-x) := by
  have h := integral_pair_shift (differentiable_phi z)
    (fun _ hw => phi_uniform (z := z) le_rfl hw) x
  simp_rw [weight, div_mul_eq_mul_div]
  rw [integral_div, h, mul_comm _ (phi z _), mul_div_cancel_right₀]
  exact mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)

end UniqueCFT.Modular.Contour
end
