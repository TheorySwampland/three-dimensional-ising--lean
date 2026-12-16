module

public import UniqueCFT.Observation.Erasure.Pair

/-! Measurability, integrability and the Gaussian replica identity for
arbitrary finite pair tests and an arbitrary external observation law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure.Experiment

open MeasureTheory Real Filter UniqueCFT.Observation

open Mixture ProbabilityTheory
open scoped RealInnerProductSpace

variable {B Ω Ω' E : Type*} [MeasurableSpace B] [Fintype Ω] [Fintype Ω']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (A : Experiment B Ω Ω' E) (W : Ω → Ω' → ℝ)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem measurable_erased : Measurable (A.erased W) :=
  Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    ((A.mP i).mul (A.mQ j)).mul_const _

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem integrable_erased {ρ : Measure B} [IsFiniteMeasure ρ] :
    Integrable (A.erased W) ρ := by
  apply Integrable.of_bound (A.measurable_erased W).aestronglyMeasurable (∑ i, ∑ j, |W i j|)
  exact Eventually.of_forall fun b => by
    rw [Real.norm_eq_abs]
    exact pairMean_abs_le _ _ W (A.hP b) (A.sP b) (A.hQ b) (A.sQ b)

variable [MeasurableSpace E] [BorelSpace E]

private theorem measurable_post {Z : Type*} [Fintype Z] (P : B → Z → ℝ) (S : Z → E)
    (mP : ∀ i, Measurable (fun b => P b i)) (i : Z) :
    Measurable (fun z : B × E => posterior (P z.1) S z.2 i) :=
  (((mP i).comp measurable_fst).mul ((Gaussian.continuous_kernel (S i)).measurable.comp
    measurable_snd)).div (measurable_conditionalDensity P S mP)

theorem measurable_full : Measurable (A.full W) :=
  Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    ((measurable_post A.P A.S A.mP i).mul (measurable_post A.Q A.T A.mQ j)).mul_const _

theorem integrable_weight_full {μ : Measure (B × E)} {g : B × E → ℝ} (hg : Integrable g μ) :
    Integrable (fun z => g z * A.full W z) μ := by
  apply (hg.norm.mul_const (∑ i, ∑ j, |W i j|)).mono'
  · exact (hg.aemeasurable.mul (A.measurable_full W).aemeasurable).aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    rw [norm_mul, Real.norm_eq_abs (A.full W z)]
    exact mul_le_mul_of_nonneg_left (A.full_abs_le W z) (norm_nonneg _)

variable [FiniteDimensional ℝ E] {ρ : Measure B} [IsProbabilityMeasure ρ]

theorem integrable_model : Integrable A.model (ρ.prod (stdGaussian E)) :=
  integrable_conditionalDensity_mul ρ A.P A.Q A.S A.T A.mP A.hP A.sP A.mQ A.hQ A.sQ

theorem integrable_model_full :
    Integrable (fun z => A.model z * A.full W z) (ρ.prod (stdGaussian E)) :=
  A.integrable_weight_full W A.integrable_model

/-- Both posterior denominators cancel. Integrating the independent noise
leaves the exponential overlap of the two erased configurations. -/
theorem integral_model_full :
    (∫ z, A.model z * A.full W z ∂ρ.prod (stdGaussian E)) =
      ∫ b, ∑ i, ∑ j, A.P b i * A.Q b j * W i j * exp ⟪A.S i, A.T j⟫ ∂ρ := by
  rw [integral_prod _ (A.integrable_model_full W)]
  exact integral_congr_ae (Eventually.of_forall fun b =>
    integral_density_mul_replica _ _ _ _ W (A.hP b) (A.sP b) (A.hQ b) (A.sQ b))

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace Ω'] [MeasurableSingletonClass Ω']

/-- Erased joint law of the external observation and the two samples. -/
def law (ρ : Measure B) : Measure (B × Ω × Ω') := replicaLaw ρ A.P A.Q

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] in
instance probability_law : IsProbabilityMeasure (A.law ρ) :=
  isProbabilityMeasure_replicaLaw ρ A.P A.Q A.mP A.hP A.sP A.mQ A.hQ A.sQ

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] in
theorem integrable_test : Integrable (fun z => W z.2.1 z.2.2) (A.law ρ) := by
  have hi : Integrable (Function.uncurry W) (Measure.map Prod.snd (A.law ρ)) :=
    Integrable.of_finite
  exact hi.comp_measurable measurable_snd

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] in
theorem integral_test :
    (∫ z, W z.2.1 z.2.2 ∂A.law ρ) = ∫ b, A.erased W b ∂ρ :=
  integral_replicaLaw ρ A.P A.Q A.mP A.hP A.mQ A.hQ _ (A.integrable_test W)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem integrable_tilt_test :
    Integrable (fun z => A.tilt z * W z.2.1 z.2.2) (A.law ρ) :=
  A.integrable_test (fun i j => exp ⟪A.S i, A.T j⟫ * W i j)

/-- The replica identity on the joint erased law. -/
theorem integral_model_full_eq :
    (∫ z, A.model z * A.full W z ∂ρ.prod (stdGaussian E)) =
      ∫ z, A.tilt z * W z.2.1 z.2.2 ∂A.law ρ := by
  rw [A.integral_model_full W]
  have h := A.integral_test (ρ := ρ) (fun i j => exp ⟪A.S i, A.T j⟫ * W i j)
  refine Eq.trans ?_ h.symm
  simp only [erased, pairMean, mul_comm (exp _), mul_assoc]

end UniqueCFT.Erasure.Experiment
end
