module

public import UniqueCFT.Observation.Signal
public import UniqueCFT.Observation.GaussianBessel

/-! Projection of a bounded smooth observable whose derivative is given
in unnormalized signal directions. Zero directions are allowed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Signal

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem norm_sq_sum_integral_gradient_le (v : ι → E) (f : E → ℝ) (g : ι → E → ℝ)
    {C : ℝ} (b : ι → ℝ) (hf : ContDiff ℝ 1 f) (hC : ∀ y, |f y| ≤ C)
    (hg : ∀ i, Measurable (g i)) (hb : ∀ i y, |g i y| ≤ b i)
    (hd : ∀ y, fderiv ℝ f y = innerSL ℝ (∑ i, g i y • v i)) (a : E) :
    ‖∑ i, (∫ y, g i (y + a) ∂stdGaussian E) • v i‖ ^ 2 ≤ C ^ 2 := by
  let F := fun y => f (y + a)
  let V := ∑ i, (∫ y, g i (y + a) ∂stdGaussian E) • v i
  have hc : ContDiff ℝ 1 F := hf.comp (contDiff_id.add contDiff_const)
  have hF (y : E) : ‖fderiv ℝ F y‖ ≤ ∑ i, b i * ‖v i‖ := by
    unfold F
    rw [fderiv_comp_add_right, hd, innerSL_apply_norm]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb i _) (norm_nonneg _)
  refine Gaussian.norm_sq_le_of_integral_fderiv V F hc (fun _ => hC _) hF ?_
  have he (y : E) : fderiv ℝ F y V = ∑ i, g i (y + a) * ⟪v i, V⟫ := by
    unfold F
    rw [fderiv_comp_add_right, hd, innerSL_apply_apply, sum_inner]
    simp only [real_inner_smul_left]
  have hi (i : ι) : Integrable (fun y => g i (y + a)) (stdGaussian E) :=
    Integrable.of_bound ((hg i).comp (measurable_id.add_const a)).aestronglyMeasurable (b i)
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb i _)
  simp only [he]
  rw [integral_finsetSum _ (fun i _ => Integrable.mul_const (hi i) ⟪v i, V⟫)]
  simp only [integral_mul_const]
  rw [← real_inner_self_eq_norm_sq]
  exact (sum_inner _ _ V).trans (Finset.sum_congr rfl fun i _ => real_inner_smul_left _ _ _)

theorem Orthogonal.sum_sq_integral_gradient_le {v : ι → E} (hv : Orthogonal v)
    (f : E → ℝ) (g : ι → E → ℝ) {C : ℝ} (b : ι → ℝ)
    (hf : ContDiff ℝ 1 f) (hC : ∀ y, |f y| ≤ C)
    (hg : ∀ i, Measurable (g i)) (hb : ∀ i y, |g i y| ≤ b i)
    (hd : ∀ y, fderiv ℝ f y = innerSL ℝ (∑ i, g i y • v i)) (a : E) :
    (∑ i, ‖v i‖ ^ 2 * (∫ y, g i (y + a) ∂stdGaussian E) ^ 2) ≤ C ^ 2 := by
  rw [← hv.norm_sum_sq]
  exact norm_sq_sum_integral_gradient_le v f g b hf hC hg hb hd a

end UniqueCFT.Observation.Signal
end
