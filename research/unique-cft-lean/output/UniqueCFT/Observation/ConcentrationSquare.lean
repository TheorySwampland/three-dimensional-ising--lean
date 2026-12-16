module

public import UniqueCFT.Observation.Concentration
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Dimension-free Gaussian square exponential moments. Apply the convex rotation
estimate directly to `t ↦ exp (a * t²)`. A one-dimensional variance doubling
then gives the bound, including the zero-derivative case.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory Real

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A bound on a square exponential moment, including its finiteness. -/
structure SquareExpBound (μ : Measure Ω) (m : Ω → ℝ) (a K : ℝ) : Prop where
  integrable : Integrable (fun z => exp (a * m z ^ 2)) μ
  integral_le : (∫ z, exp (a * m z ^ 2) ∂μ) ≤ K

theorem SquareExpBound.mono {μ : Measure Ω} {m : Ω → ℝ} {a K L : ℝ}
    (h : SquareExpBound μ m a K) (hle : K ≤ L) :
    SquareExpBound μ m a L := ⟨h.integrable, h.integral_le.trans hle⟩

end UniqueCFT.Observation

namespace UniqueCFT.Observation.Gaussian

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Set Filter
open scoped NNReal

private theorem gaussian_square {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ x, exp (x ^ 2 / (4 * v)) ∂gaussianReal 0 v) = √2 := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast pos_of_ne_zero hv
  have he (x : ℝ) :
      gaussianPDFReal 0 v x • exp (x ^ 2 / (4 * v)) = √2 * gaussianPDFReal 0 (2 * v) x := by
    simp only [gaussianPDFReal, sub_zero, smul_eq_mul, NNReal.coe_mul, NNReal.coe_ofNat]
    rw [mul_assoc, ← exp_add, ← mul_assoc (√2),
      show 2 * π * (2 * (v : ℝ)) = 2 * (2 * π * v) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_inv_rev, ← mul_assoc, mul_comm (√2), mul_assoc _ (√2),
      mul_inv_cancel₀ (by positivity : (√(2 : ℝ)) ≠ 0), mul_one]
    congr 2
    field_simp
    ring
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [he, integral_const_mul, integral_gaussianPDFReal_eq_one 0
    (by positivity : (2 * v : ℝ≥0) ≠ 0), mul_one]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem dual_square (A : StrongDual ℝ E) (hA : A ≠ 0) :
    (∫ y, exp (A y ^ 2 / (4 * ‖A‖ ^ 2)) ∂stdGaussian E) = √2 := by
  let v := (‖A‖ ^ 2).toNNReal
  have hv : (v : ℝ) = ‖A‖ ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hv' : v ≠ 0 := by
    intro h
    rw [h, NNReal.coe_zero] at hv
    exact (by positivity : 0 < ‖A‖ ^ 2).ne hv
  have he : (stdGaussian E).map A = gaussianReal 0 v := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian]
  have hc : Continuous (fun x : ℝ => exp (x ^ 2 / (4 * (v : ℝ)))) := by fun_prop
  have hi := integral_map (μ := stdGaussian E) A.continuous.aemeasurable
    hc.aestronglyMeasurable
  rw [he, gaussian_square hv'] at hi
  simpa only [hv] using hi.symm

/-- The one-dimensional comparison for any continuous linear functional. -/
theorem exp_sq_dual_le (A : StrongDual ℝ E) {a : ℝ}
    (ha : a * ‖A‖ ^ 2 ≤ 1 / 4) :
    Integrable (fun y => exp (a * A y ^ 2)) (stdGaussian E) ∧
    (∫ y, exp (a * A y ^ 2) ∂stdGaussian E) ≤ √2 := by
  by_cases hA : A = 0
  · simp [hA, Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2)]
  have he := dual_square A hA
  have hI : Integrable (fun y => exp (A y ^ 2 / (4 * ‖A‖ ^ 2))) (stdGaussian E) := by
    by_contra h
    exact (by positivity : (0 : ℝ) < √2).ne ((integral_undef h).symm.trans he)
  have hle (y : E) : exp (a * A y ^ 2) ≤ exp (A y ^ 2 / (4 * ‖A‖ ^ 2)) := by
    rw [Real.exp_le_exp, le_div_iff₀ (by positivity)]
    calc
      _ = (4 * (a * ‖A‖ ^ 2)) * A y ^ 2 := by ring
      _ ≤ 1 * A y ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = _ := one_mul _
  have hi := hI.mono_nonneg (by fun_prop)
    (Eventually.of_forall fun _ => (exp_pos _).le) (Eventually.of_forall hle)
  exact ⟨hi, (integral_mono hi hI hle).trans_eq he⟩

private theorem convex_exp_square {a : ℝ} (ha : 0 ≤ a) :
    ConvexOn ℝ univ (fun t : ℝ => exp (a * t ^ 2)) := by
  have hc : ConvexOn ℝ univ (fun t : ℝ => a * t ^ 2) := even_two.convexOn_pow.smul ha
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy s t hs ht h
  refine (Real.exp_le_exp.mpr (hc.2 hx hy hs ht h)).trans ?_
  exact convexOn_exp.2 (mem_univ _) (mem_univ _) hs ht h

variable {f : E → ℝ} {a : ℝ}

private theorem arcSlope_sq_le (x : E)
    (ha : a * π ^ 2 * ‖fderiv ℝ f x‖ ^ 2 ≤ 1) :
    Integrable (fun y => exp (a * arcSlope f (x, y) ^ 2)) (stdGaussian E) ∧
    (∫ y, exp (a * arcSlope f (x, y) ^ 2) ∂stdGaussian E) ≤ √2 := by
  have hb : a * (-(π / 2)) ^ 2 * ‖fderiv ℝ f x‖ ^ 2 ≤ 1 / 4 := by
    linear_combination ha / 4
  simp only [arcSlope, mul_pow, ← mul_assoc]
  exact exp_sq_dual_le _ hb

/-- A pointwise squared gradient bound implies a dimension-free square
exponential moment for the centered observable. -/
theorem squareExpBound_centered (hf : ContDiff ℝ 1 f) (hfi : Integrable f (stdGaussian E))
    (ha : 0 ≤ a) (hsmall : ∀ x, a * π ^ 2 * ‖fderiv ℝ f x‖ ^ 2 ≤ 1) :
    SquareExpBound (stdGaussian E) (fun x => f x - ∫ y, f y ∂stdGaussian E) a (√2) := by
  let g := fun t : ℝ => exp (a * t ^ 2)
  have hg : Continuous g := by unfold g; fun_prop
  have hI : Integrable (g ∘ arcSlope f) ((stdGaussian E).prod (stdGaussian E)) := by
    refine (integrable_prod_iff (hg.comp (continuous_arcSlope hf)).aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun x => (arcSlope_sq_le x (hsmall x)).1, ?_⟩
    refine (integrable_const (√2)).mono_nonneg
      (hg.comp (continuous_arcSlope hf)).aestronglyMeasurable.norm.integral_prod_right'
      (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    refine Eventually.of_forall fun x => ?_
    simpa only [Function.comp_apply, g, Real.norm_of_nonneg (exp_pos _).le] using
      (arcSlope_sq_le x (hsmall x)).2
  obtain ⟨hi, he⟩ := convex_centered_le hf hfi hg (convex_exp_square ha)
    (fun _ => (exp_pos _).le) hI
  refine ⟨hi, he.trans ?_⟩
  rw [integral_prod (fun z => g (arcSlope f z)) hI]
  refine (integral_mono hI.integral_prod_left (integrable_const (√2))
    (fun x => (arcSlope_sq_le x (hsmall x)).2)).trans_eq ?_
  simp

/-- For a zero-mean posterior this directly controls its second-order
exponential tail. No condition is imposed on the number of coordinates. -/
theorem squareExpBound_of_gradient (hf : ContDiff ℝ 1 f) (hfi : Integrable f (stdGaussian E))
    (hz : (∫ x, f x ∂stdGaussian E) = 0) (ha : 0 ≤ a)
    (hsmall : ∀ x, a * π ^ 2 * ‖fderiv ℝ f x‖ ^ 2 ≤ 1) :
    SquareExpBound (stdGaussian E) f a (√2) := by
  simpa only [hz, sub_zero] using squareExpBound_centered hf hfi ha hsmall

end UniqueCFT.Observation.Gaussian
end
