module

public import UniqueCFT.Observation.RotationJensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Ring

/-!
Exponential Gaussian comparison. Integration over the independent velocity gives
an exponential of the squared derivative. This version handles arbitrary real
Laplace parameters and does not require a deterministic Lipschitz bound.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gaussian

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Set Filter

/-- Exponential weight of the squared derivative at Laplace parameter `p`. -/
def energy (p : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  exp (π ^ 2 / 8 * p ^ 2 * ‖fderiv ℝ f x‖ ^ 2)

theorem energy_pos (p : ℝ) (f : E → ℝ) (x : E) : 0 < energy p f x := exp_pos _

theorem energy_neg (p : ℝ) (f : E → ℝ) : energy (-p) f = energy p f := by
  ext
  simp [energy]

variable {f : E → ℝ} {p : ℝ}

theorem continuous_energy (p : ℝ) (hf : ContDiff ℝ 1 f) : Continuous (energy p f) :=
  (continuous_const.mul ((hf.continuous_fderiv one_ne_zero).norm.pow _)).rexp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Integrating the velocity contributes the scalar Gaussian Laplace transform. -/
theorem mgf_dual (A : StrongDual ℝ E) (t : ℝ) :
    mgf A (stdGaussian E) t = exp (‖A‖ ^ 2 * t ^ 2 / 2) := by
  have h : HasLaw A (gaussianReal 0 (‖A‖ ^ 2).toNNReal) (stdGaussian E) := by
    refine ⟨A.continuous.aemeasurable, ?_⟩
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian]
  rw [mgf_gaussianReal h, Real.coe_toNNReal _ (sq_nonneg _), zero_mul, zero_add]

private theorem arcSlope_mgf (f : E → ℝ) (p : ℝ) (x : E) :
    (∫ y, exp (p * arcSlope f (x, y)) ∂stdGaussian E) = energy p f x := by
  simp only [arcSlope, ← mul_assoc]
  rw [← mgf, mgf_dual, energy]
  congr 1
  ring

private theorem arcSlope_exp_integrable (hf : ContDiff ℝ 1 f)
    (hi : Integrable (energy p f) (stdGaussian E)) :
    Integrable (fun z => exp (p * arcSlope f z)) ((stdGaussian E).prod (stdGaussian E)) := by
  have hc : Continuous (fun z => exp (p * arcSlope f z)) :=
    (continuous_const (y := p) |>.mul (continuous_arcSlope hf)).rexp
  refine (integrable_prod_iff hc.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · refine Eventually.of_forall fun x => ?_
    simp only [arcSlope, ← mul_assoc]
    rw [← mgf_pos_iff, mgf_dual]
    exact exp_pos _
  · simpa only [Real.norm_of_nonneg (exp_pos _).le, arcSlope_mgf] using hi

/-- Exponential difference comparison for independent Gaussian copies.
The proof needs no integrability hypothesis on `f` itself. -/
theorem exp_difference_le (hf : ContDiff ℝ 1 f)
    (hi : Integrable (energy p f) (stdGaussian E)) :
    Integrable (fun z : E × E => exp (p * (f z.1 - f z.2)))
      ((stdGaussian E).prod (stdGaussian E)) ∧
    (∫ z : E × E, exp (p * (f z.1 - f z.2)) ∂(stdGaussian E).prod (stdGaussian E)) ≤
      ∫ x, energy p f x ∂stdGaussian E := by
  have h := arcSlope_exp_integrable hf hi
  obtain ⟨hI, he⟩ := convex_difference_le hf
    (g := fun t => exp (p * t)) (by fun_prop)
    (convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ p)) (fun _ => (exp_pos _).le) h
  rw [integral_prod _ h] at he
  simpa only [arcSlope_mgf] using And.intro hI he

/-- The exponential-moment form of the centered Gaussian rotation inequality. -/
theorem exp_centered_le (hf : ContDiff ℝ 1 f) (hfi : Integrable f (stdGaussian E))
    (hi : Integrable (energy p f) (stdGaussian E)) :
    Integrable (fun x => exp (p * (f x - ∫ y, f y ∂stdGaussian E))) (stdGaussian E) ∧
    (∫ x, exp (p * (f x - ∫ y, f y ∂stdGaussian E)) ∂stdGaussian E) ≤
      ∫ x, energy p f x ∂stdGaussian E := by
  have h := arcSlope_exp_integrable hf hi
  obtain ⟨hI, he⟩ := convex_centered_le hf hfi
    (g := fun t => exp (p * t)) (by fun_prop)
    (convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ p)) (fun _ => (exp_pos _).le) h
  rw [integral_prod _ h] at he
  simpa only [arcSlope_mgf] using And.intro hI he

end UniqueCFT.Observation.Gaussian
end
