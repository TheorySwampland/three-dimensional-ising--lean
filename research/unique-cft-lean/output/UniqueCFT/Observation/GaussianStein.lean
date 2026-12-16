module

public import UniqueCFT.Observation.GaussianShift
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith

/-! Gaussian integration by parts in any finite-dimensional real observation
space, obtained by differentiating the translation formula. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gaussian

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem exp_derivative_bound {t x u M : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) (hu : |u| ≤ M) :
    ‖Real.exp (t * x) * x * u‖ ≤ (Real.exp (2 * x) + Real.exp (-(2 * x))) * M := by
  have hx : |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
  have htx : t * x ≤ |x| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ht)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul ?_ hu (abs_nonneg _) (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  calc
    _ ≤ Real.exp |x| * Real.exp |x| :=
      mul_le_mul (Real.exp_le_exp.mpr htx) hx (abs_nonneg _) (Real.exp_pos _).le
    _ = Real.exp |2 * x| := by rw [← Real.exp_add, abs_mul (2 : ℝ) x, abs_of_pos (show (0 : ℝ) < 2 from zero_lt_two), two_mul]
    _ ≤ _ := Real.exp_abs_le _

private theorem hasDerivAt_exp_integral (v : E) (f : E → ℝ) {M : ℝ}
    (hf : Continuous f) (hM : ∀ y, |f y| ≤ M) :
    HasDerivAt (fun t : ℝ => ∫ y, Real.exp (t * ⟪v, y⟫) * f y ∂stdGaussian E)
      (∫ y, ⟪v, y⟫ * f y ∂stdGaussian E) 0 := by
  let F := fun (t : ℝ) y => Real.exp (t * ⟪v, y⟫) * f y
  let G := fun (t : ℝ) y => Real.exp (t * ⟪v, y⟫) * ⟪v, y⟫ * f y
  let b := fun y => (Real.exp (2 * ⟪v, y⟫) + Real.exp (-(2 * ⟪v, y⟫))) * M
  have hi : Integrable (F 0) (stdGaussian E) := by
    have h : Integrable f (stdGaussian E) := Integrable.of_bound hf.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hM y)
    simpa only [F, zero_mul, Real.exp_zero, one_mul] using h
  have hb : Integrable b (stdGaussian E) := by
    simpa only [b, real_inner_smul_left, inner_neg_left, Pi.add_apply] using
      Integrable.mul_const ((integrable_exp_inner ((2 : ℝ) • v)).add
        (integrable_exp_inner (-((2 : ℝ) • v)))) M
  have hd (y : E) (t : ℝ) : HasDerivAt (fun s => F s y) (G t y) t := by
    simpa only [F, G, id_eq, one_mul] using
      (((hasDerivAt_id t).mul_const ⟪v, y⟫).exp.mul_const (f y))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (Icc_mem_nhds (neg_lt_zero.mpr zero_lt_one) zero_lt_one)
    (Filter.Eventually.of_forall fun t => (show Continuous (F t) by unfold F; fun_prop).aestronglyMeasurable)
    hi (show Continuous (G 0) by unfold G; fun_prop).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y _ ht => exp_derivative_bound ht (hM y))
    hb (Filter.Eventually.of_forall fun y t _ => hd y t)
  simpa only [F, G, zero_mul, Real.exp_zero, one_mul] using h.2

private theorem hasDerivAt_shift_integral (v : E) (f : E → ℝ) {M C : ℝ}
    (hf : ContDiff ℝ 1 f) (hM : ∀ y, |f y| ≤ M) (hC : ∀ y, ‖fderiv ℝ f y‖ ≤ C) :
    HasDerivAt (fun t : ℝ => ∫ y, f (y + t • v) ∂stdGaussian E)
      (∫ y, fderiv ℝ f y v ∂stdGaussian E) 0 := by
  let F := fun (t : ℝ) (y : E) => f (y + t • v)
  let G := fun (t : ℝ) (y : E) => fderiv ℝ f (y + t • v) v
  have hcont := hf.continuous
  have hdcont := hf.continuous_fderiv (by simp)
  have hi : Integrable (F 0) (stdGaussian E) := by
    have h : Integrable f (stdGaussian E) := Integrable.of_bound hcont.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hM y)
    simpa only [F, zero_smul, add_zero] using h
  have hd (y : E) (t : ℝ) : HasDerivAt (fun s => F s y) (G t y) t := by
    have h : HasDerivAt (fun s : ℝ => y + s • v) v t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add y
    exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h)
  have hb (y : E) (t : ℝ) : ‖G t y‖ ≤ C * ‖v‖ :=
    ((fderiv ℝ f _).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (Filter.univ_mem)
    (Filter.Eventually.of_forall fun t => (show Continuous (F t) by unfold F; fun_prop).aestronglyMeasurable)
    hi (show Continuous (G 0) by unfold G; fun_prop).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y t _ => hb y t)
    (integrable_const _) (Filter.Eventually.of_forall fun y t _ => hd y t)
  simpa only [F, G, zero_smul, add_zero] using h.2

/-- Directional Gaussian integration by parts for a bounded observable with
bounded continuous derivative. -/
theorem integral_inner_mul_eq_integral_fderiv (v : E) (f : E → ℝ) {M C : ℝ}
    (hf : ContDiff ℝ 1 f) (hM : ∀ y, |f y| ≤ M) (hC : ∀ y, ‖fderiv ℝ f y‖ ≤ C) :
    (∫ y, ⟪v, y⟫ * f y ∂stdGaussian E) = ∫ y, fderiv ℝ f y v ∂stdGaussian E := by
  have h₁ := hasDerivAt_exp_integral v f hf.continuous hM
  have h₂ := hasDerivAt_shift_integral v f hf hM hC
  have h₃ : HasDerivAt (fun t : ℝ => Real.exp (t ^ 2 * ‖v‖ ^ 2 / 2)) 0 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖v‖ ^ 2)).div_const 2).exp
  have he (t : ℝ) :
      (∫ y, Real.exp (t * ⟪v, y⟫) * f y ∂stdGaussian E) =
        Real.exp (t ^ 2 * ‖v‖ ^ 2 / 2) * ∫ y, f (y + t • v) ∂stdGaussian E := by
    rw [← integral_kernel_mul_test (t • v) f hf.continuous.measurable, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [kernel_smul, Real.exp_sub, ← mul_assoc, mul_div_cancel₀ _ (Real.exp_pos _).ne']
  rw [funext he] at h₁
  simpa using h₁.unique (h₃.fun_mul h₂)

end UniqueCFT.Observation.Gaussian
end
