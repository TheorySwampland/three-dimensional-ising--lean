module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Positivity

/-! Plancherel for continuous integrable Hilbert-space functions with
integrable Fourier transform. The proof uses the integral form of Fourier
inversion, so no identification with equivalence classes is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Cocycle

open MeasureTheory FourierTransform Filter
open scoped Real ComplexInnerProductSpace

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ → E}

theorem continuous_transform (hi : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hi

theorem transform_integrable (hf : ContDiff ℝ 2 f)
    (h : ∀ k ≤ 2, Integrable (iteratedDeriv k f)) : Integrable (𝓕 f) := by
  have hi : Integrable f := by simpa using h 0 (by decide)
  let C := (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 f v‖
  refine (integrable_inv_one_add_sq.const_mul C).mono'
    (continuous_transform hi).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact Real.one_add_sq_mul_norm_fourier_le hf h t

theorem transform_sq_integrable (hi : Integrable f) (ht : Integrable (𝓕 f)) :
    Integrable (fun x => ‖𝓕 f x‖ ^ 2) := by
  refine (ht.norm.mul_const (∫ v, ‖f v‖)).mono'
    ((continuous_transform hi).norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm f x) (norm_nonneg (𝓕 f x))

end Normed

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {f : ℝ → H}

theorem integral_transform_sq (hc : Continuous f) (hi : Integrable f) (ht : Integrable (𝓕 f)) :
    (∫ t, ‖𝓕 f t‖ ^ 2) = ∫ u, ‖f u‖ ^ 2 := by
  have h := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip
    (L := innerₗ ℝ) (innerSL ℂ) Real.continuous_fourierChar continuous_inner hi ht
  have he : (innerₗ ℝ).flip = innerₗ ℝ := by
    ext
    rfl
  rw [he] at h
  change (∫ t, ⟪𝓕 f t, 𝓕 f t⟫) = ∫ u, ⟪f u, 𝓕⁻ (𝓕 f) u⟫ at h
  rw [hc.fourierInv_fourier_eq hi ht] at h
  apply Complex.ofReal_injective
  simpa only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal] using! h

end UniqueCFT.Entropy.Cocycle
end
