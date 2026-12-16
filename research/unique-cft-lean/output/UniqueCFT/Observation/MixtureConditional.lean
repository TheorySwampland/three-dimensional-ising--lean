module

public import UniqueCFT.Observation.Mixture
public import UniqueCFT.Observation.Entropy.Product

/-! Finite signal mixtures after conditioning on an exterior record.
The exterior reference can be any probability measure, in particular
the true input law when the readout model is mismatched. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture

open MeasureTheory ProbabilityTheory Gaussian
open scoped RealInnerProductSpace

variable {X : Type*} {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Conditional likelihood of the interior observations, expressed against
the product of the exterior reference and fresh interior noise. -/
def conditionalDensity (p : X → Ω → ℝ) (S : Ω → E) (z : X × E) : ℝ :=
  density (p z.1) S z.2

theorem density_le_unitWeights (p : Ω → ℝ) (S : Ω → E)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (y : E) :
    density p S y ≤ density (fun _ => 1) S y := by
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (kernel_pos _ _).le
  exact (Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)).trans_eq hp1

variable [MeasurableSpace X] [MeasurableSpace E] [BorelSpace E]
  (ρ : Measure X) (p : X → Ω → ℝ) (q : X → Ω' → ℝ) (S : Ω → E) (T : Ω' → E)
  (mp : ∀ i, Measurable fun x => p x i) (hp : ∀ x i, 0 ≤ p x i)
  (hp1 : ∀ x, ∑ i, p x i = 1)
  (mq : ∀ j, Measurable fun x => q x j) (hq : ∀ x j, 0 ≤ q x j)
  (hq1 : ∀ x, ∑ j, q x j = 1)

include mp in
theorem measurable_conditionalDensity : Measurable (conditionalDensity p S) :=
  Finset.measurable_fun_sum _ fun i _ =>
    ((mp i).comp measurable_fst).mul ((continuous_kernel (S i)).measurable.comp measurable_snd)

variable [FiniteDimensional ℝ E] [IsProbabilityMeasure ρ]

include mp hp hp1

theorem isDensity_conditionalDensity :
    IsDensity (ρ.prod (stdGaussian E)) (conditionalDensity p S) :=
  isDensity_prod (measurable_conditionalDensity p S mp)
    (Filter.Eventually.of_forall fun x => isDensity (p x) S (hp x) (hp1 x))

include mq hq hq1 in
theorem integrable_conditionalDensity_mul :
    Integrable (fun z => conditionalDensity p S z * conditionalDensity q T z)
      (ρ.prod (stdGaussian E)) := by
  have hi := (integrable_density_mul (fun _ => 1) (fun _ => 1) S T).comp_snd ρ
  refine hi.mono' ((measurable_conditionalDensity p S mp).mul
    (measurable_conditionalDensity q T mq)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun z => ?_
  have h₁ := (density_pos _ S (hp z.1) (hp1 z.1) z.2).le
  have h₂ := (density_pos _ T (hq z.1) (hq1 z.1) z.2).le
  have h₃ := density_le_unitWeights _ S (hp z.1) (hp1 z.1) z.2
  have h₄ := density_le_unitWeights _ T (hq z.1) (hq1 z.1) z.2
  unfold conditionalDensity
  rw [Real.norm_of_nonneg (mul_nonneg h₁ h₂)]
  exact mul_le_mul h₃ h₄ h₂ (h₁.trans h₃)

theorem integrable_conditionalDensity_sq :
    Integrable (fun z => conditionalDensity p S z ^ 2) (ρ.prod (stdGaussian E)) := by
  simp only [sq]
  exact integrable_conditionalDensity_mul ρ p p S S mp hp hp1 mp hp hp1

include mq hq hq1

theorem integrable_conditionalDensity_sub_sq :
    Integrable (fun z => (conditionalDensity p S z - conditionalDensity q T z) ^ 2)
      (ρ.prod (stdGaussian E)) := by
  have hi := integrable_conditionalDensity_mul ρ p q S T mp hp hp1 mq hq hq1
  simp only [sub_sq, mul_assoc]
  exact ((integrable_conditionalDensity_sq ρ p S mp hp hp1).sub
    (hi.const_mul 2)).add (integrable_conditionalDensity_sq ρ q T mq hq hq1)

theorem integral_conditionalDensity_mul :
    (∫ z, conditionalDensity p S z * conditionalDensity q T z ∂ρ.prod (stdGaussian E)) =
      ∫ x, overlap (p x) (q x) S T ∂ρ := by
  rw [integral_prod _ (integrable_conditionalDensity_mul ρ p q S T mp hp hp1 mq hq hq1)]
  simp only [conditionalDensity, integral_density_mul]

theorem integral_conditionalDensity_mul_smul (s t : ℝ) :
    (∫ z, conditionalDensity p (fun i => s • S i) z *
      conditionalDensity q (fun j => t • T j) z ∂ρ.prod (stdGaussian E)) =
      ∫ x, ∑ i, ∑ j, p x i * q x j * Real.exp (s * t * ⟪S i, T j⟫) ∂ρ := by
  rw [integral_conditionalDensity_mul ρ p q _ _ mp hp hp1 mq hq hq1]
  simp only [overlap, real_inner_smul_left, real_inner_smul_right, mul_assoc, mul_left_comm t s]

end UniqueCFT.Observation.Mixture
end
