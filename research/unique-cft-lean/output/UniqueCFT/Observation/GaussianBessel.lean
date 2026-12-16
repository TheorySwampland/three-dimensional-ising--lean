module

public import UniqueCFT.Observation.GaussianStein
import Mathlib.Tactic.Linarith

/-! Projection onto the linear Gaussian observations. Testing in the
direction of the coefficient vector gives the full squared-norm bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gaussian

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrable_inner_sq (v : E) :
    Integrable (fun y => ⟪v, y⟫ ^ 2) (stdGaussian E) :=
  (IsGaussian.memLp_dual (stdGaussian E) (innerSL ℝ v) 2 (by simp)).integrable_sq

theorem integral_inner_sq (v : E) :
    (∫ y, ⟪v, y⟫ ^ 2 ∂stdGaussian E) = ‖v‖ ^ 2 := by
  have h := variance_dual_stdGaussian (innerSL ℝ v)
  rw [variance_eq_integral (by fun_prop), integral_strongDual_stdGaussian] at h
  simpa only [sub_zero, innerSL_apply_apply, innerSL_apply_norm] using h

/-- A linear Gaussian coefficient of a bounded observable has squared
norm at most the square of the bound. Only the identity in its own direction is needed. -/
theorem norm_sq_le_of_integral_inner_mul (v : E) (f : E → ℝ) {M : ℝ}
    (hf : Measurable f) (hM : ∀ y, |f y| ≤ M)
    (hv : ‖v‖ ^ 2 = ∫ y, ⟪v, y⟫ * f y ∂stdGaussian E) : ‖v‖ ^ 2 ≤ M ^ 2 := by
  have hi : Integrable (fun y => ⟪v, y⟫ * f y) (stdGaussian E) :=
    (IsGaussian.integrable_dual (stdGaussian E) (innerSL ℝ v)).mul_bdd
      hf.aestronglyMeasurable (c := M)
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hM y)
  have hle (y : E) : 2 * (⟪v, y⟫ * f y) ≤ ⟪v, y⟫ ^ 2 + M ^ 2 := by
    have h := sq_le_sq.mpr ((hM y).trans (le_abs_self M))
    nlinarith [sq_nonneg (⟪v, y⟫ - f y)]
  have h := integral_mono (hi.const_mul 2)
    ((integrable_inner_sq v).fun_add (integrable_const (M ^ 2))) hle
  rw [integral_const_mul, integral_add (integrable_inner_sq v) (integrable_const _),
    integral_inner_sq, integral_const, probReal_univ, one_smul] at h
  linarith

/-- The same bound when the coefficient is known from the expected
derivative, by Gaussian integration by parts. -/
theorem norm_sq_le_of_integral_fderiv (v : E) (f : E → ℝ) {M C : ℝ}
    (hf : ContDiff ℝ 1 f) (hM : ∀ y, |f y| ≤ M) (hC : ∀ y, ‖fderiv ℝ f y‖ ≤ C)
    (hv : ‖v‖ ^ 2 = ∫ y, fderiv ℝ f y v ∂stdGaussian E) : ‖v‖ ^ 2 ≤ M ^ 2 :=
  norm_sq_le_of_integral_inner_mul v f hf.continuous.measurable hM
    (hv.trans (integral_inner_mul_eq_integral_fderiv v f hf hM hC).symm)

theorem norm_sq_le_one_of_integral_inner_mul (v : E) (f : E → ℝ)
    (hf : Measurable f) (hM : ∀ y, |f y| ≤ 1)
    (hv : ‖v‖ ^ 2 = ∫ y, ⟪v, y⟫ * f y ∂stdGaussian E) : ‖v‖ ^ 2 ≤ 1 := by
  simpa only [one_pow] using norm_sq_le_of_integral_inner_mul v f hf hM hv

theorem norm_sq_le_one_of_integral_fderiv (v : E) (f : E → ℝ) {C : ℝ}
    (hf : ContDiff ℝ 1 f) (hM : ∀ y, |f y| ≤ 1) (hC : ∀ y, ‖fderiv ℝ f y‖ ≤ C)
    (hv : ‖v‖ ^ 2 = ∫ y, fderiv ℝ f y v ∂stdGaussian E) : ‖v‖ ^ 2 ≤ 1 := by
  simpa only [one_pow] using norm_sq_le_of_integral_fderiv v f hf hM hC hv

end UniqueCFT.Observation.Gaussian
end
