module

public import StressTensor.Affine.Translation.High

/-! Gaussian disintegration of a mismatched score against an arbitrary
finite-prior test. The high and low estimates refer to the same mask. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open MeasureTheory ProbabilityTheory UniqueCFT.Observation
open UniqueCFT.Observation.Mixture

variable {Ω E B F : Type*} [Fintype Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

variable (L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F)) {p : Ω → ℝ}

def sectionValue (p : Ω → ℝ) (U : Ω → E) (f : E → ℝ) (a : B × F) :=
  interiorDensity L p U a * f (join L a.1 a.2)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) {U : Ω → E}
include hp h1

theorem disintegrate {f : E → ℝ} (hf : Integrable f (Local.reportLaw p U)) :
    let μ := Local.reportLaw p (exterior L U)
    let g := sectionValue L p U f
    Integrable g (μ.prod (stdGaussian F)) ∧
    (∫ x, f x ∂Local.reportLaw p U) = ∫ y, ∫ w, g (y,w) ∂stdGaussian F ∂μ := by
  let μ := Local.reportLaw p (exterior L U)
  let hμ := Local.probability_report p (exterior L U) hp h1
  let J := fun a : B × F => f (join L a.1 a.2)
  have hd := isDensity_interiorDensity L p U hp h1 μ
  have he : MeasurableEmbedding (Gaussian.split L) :=
    (L.toHomeomorph.toMeasurableEquiv.trans
      (MeasurableEquiv.toLp 2 (B × F)).symm).measurableEmbedding
  have hm : MeasurePreserving (Gaussian.split L) (Local.reportLaw p U)
      (densityMeasure (μ.prod (stdGaussian F)) (interiorDensity L p U)) :=
    Mixture.measurePreserving_split L p U hp h1
  have hi : Integrable J (densityMeasure (μ.prod (stdGaussian F)) (interiorDensity L p U)) := by
    apply (hm.integrable_comp_emb he).mp
    simpa only [J, Function.comp_def, join_split] using hf
  have hg : Integrable (sectionValue L p U f) (μ.prod (stdGaussian F)) :=
    (hd.integrable_densityMeasure_iff J).mp hi
  refine ⟨hg, ?_⟩
  have ht := hm.integral_comp he J
  rw [hd.integral_densityMeasure] at ht
  have ht' : (∫ x, f x ∂Local.reportLaw p U) =
      ∫ a, sectionValue L p U f a ∂μ.prod (stdGaussian F) := by
    simpa only [J, join_split, expectation, sectionValue] using ht
  exact ht'.trans (integral_prod _ hg)

theorem row_disintegrate {f : E → ℝ} (hf : Integrable f (Local.reportLaw p U)) :
    let μ := Local.reportLaw p (exterior L U)
    let g := sectionValue L p U f
    (∀ᵐ y ∂μ, Integrable (fun w => g (y,w)) (stdGaussian F)) ∧
    Integrable (fun y => ∫ w, g (y,w) ∂stdGaussian F) μ ∧
    (∫ x, f x ∂Local.reportLaw p U) = ∫ y, ∫ w, g (y,w) ∂stdGaussian F ∂μ := by
  let hμ := Local.probability_report p (exterior L U) hp h1
  obtain ⟨hi,he⟩ := disintegrate L hp h1 hf
  exact ⟨hi.prod_right_ae, hi.integral_prod_left, he⟩

omit hp h1
variable (S V : Ω → E) (U : Ω → E) (g : Ω → ℝ)

def reading (p : Ω → ℝ) (S V U : Ω → E) (g : Ω → ℝ) : ℝ :=
  ∑ i, p i * ((∫ w, Local.score p S V (w + U i) ∂stdGaussian E) * g i)

include hp h1
omit [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    [MeasurableSpace B] [BorelSpace B] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem reading_eq :
    reading p S V U g = ∫ x, Local.score p S V x * mean p U g x ∂Local.reportLaw p U := by
  rw [Local.weighted_mean_mul p U g hp h1]
  have hm := (Local.continuous_score p S V hp h1).measurable
  have hi (i) := Local.integrable_shifted (U i) _ hm
    ((Local.score_shift_memLp p S V hp h1 (U i)).integrable (by norm_num))
  simp only [density, Finset.sum_mul, mul_assoc, Pi.mul_apply]
  rw [integral_finsetSum _ (fun i _ => ((hi i).const_mul (g i)).const_mul (p i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_const_mul, Gaussian.integral_kernel_mul_test _ _ hm]
  ring

end StressTensor.Affine.Translation
end
