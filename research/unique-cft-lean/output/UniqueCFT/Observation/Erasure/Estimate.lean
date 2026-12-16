module

public import UniqueCFT.Observation.Erasure.Tilt

/-! Moment inputs for the full-data and erased experiments. The external
law is arbitrary, and all density bounds are averaged over that law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure.Experiment

open MeasureTheory Real Filter UniqueCFT.Observation

open Mixture ProbabilityTheory
open scoped RealInnerProductSpace

variable {B Ω Ω' E : Type*} [MeasurableSpace B] [Fintype Ω] [Fintype Ω']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (A : Experiment B Ω Ω' E)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {ρ : Measure B} [IsProbabilityMeasure ρ]
variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace Ω'] [MeasurableSingletonClass Ω']

variable {g : B × E → ℝ} {K p : ℝ}

/-- The only probabilistic inputs to the two-step change of weights. -/
structure Estimates (ρ : Measure B) (g : B × E → ℝ) (p K : ℝ) : Prop where
  order : 1 < p
  constant : 1 ≤ K
  input : IsDensity (ρ.prod (stdGaussian E)) g
  data : DataMoments (ρ.prod (stdGaussian E)) g A.model p K
  overlap : Moments (A.law ρ) A.tilt (2 * p) K

/-- It suffices to bound positive and inverse moments of the three
likelihoods, and second moments of the two amplified signal likelihoods. -/
theorem estimates_of_moments (hp : 1 < p)
    (hg : IsDensity (ρ.prod (stdGaussian E)) g)
    (hg₁ : RpowBound (ρ.prod (stdGaussian E)) g (4 * p) K)
    (hg₂ : RpowBound (ρ.prod (stdGaussian E)) g (-(4 * p)) K)
    (hu₁ : RpowBound (ρ.prod (stdGaussian E)) (conditionalDensity A.P A.S) (8 * p) K)
    (hu₂ : RpowBound (ρ.prod (stdGaussian E)) (conditionalDensity A.P A.S) (-(8 * p)) K)
    (hv₁ : RpowBound (ρ.prod (stdGaussian E)) (conditionalDensity A.Q A.T) (8 * p) K)
    (hv₂ : RpowBound (ρ.prod (stdGaussian E)) (conditionalDensity A.Q A.T) (-(8 * p)) K)
    (hS : RpowBound (ρ.prod (stdGaussian E))
      (conditionalDensity A.P (fun i => √(2 * p) • A.S i)) 2 K)
    (hT : RpowBound (ρ.prod (stdGaussian E))
      (conditionalDensity A.Q (fun j => √(2 * p) • A.T j)) 2 K) :
    A.Estimates ρ g p (1 + K) := by
  have hK := hg₁.nonneg (hg.positive.mono fun _ h => h.le)
  exact ⟨hp, le_add_of_nonneg_right hK, hg,
    DataMoments.of_densities hg
      (isDensity_conditionalDensity ρ A.P A.S A.mP A.hP A.sP)
      (isDensity_conditionalDensity ρ A.Q A.T A.mQ A.hQ A.sQ)
      hg₁ hg₂ hu₁ hu₂ hv₁ hv₂,
    A.tilt_moments (zero_le_one.trans hp.le) hS hT⟩

variable {A} {W : Ω → Ω' → ℝ}

/-- A fourth moment averaged over the external record controls the squared
posterior test weighted by both model likelihoods. -/
theorem Estimates.model_full_square (h : A.Estimates ρ g p K)
    (h4 : (∫ b, A.erased (fun i j => W i j ^ 4) b ∂ρ) ≤ K) :
    Bound (ρ.prod (stdGaussian E)) (fun z => A.model z * A.full W z ^ 2) K := by
  have hb : Bound (A.law ρ) (fun z => W z.2.1 z.2.2 ^ 4) K :=
    ⟨Eventually.of_forall fun _ => by positivity, A.integrable_test (fun i j => W i j ^ 4),
      (A.integral_test (fun i j => W i j ^ 4)).trans_le h4⟩
  have ht := h.overlap.tilt_square h.order hb
  have hi : Bound (ρ.prod (stdGaussian E))
      (fun z => A.model z * A.full (fun i j => W i j ^ 2) z) K :=
    ⟨Eventually.of_forall fun z => mul_nonneg (A.model_pos z).le
      (A.full_nonneg _ (fun _ _ => sq_nonneg _) z),
      A.integrable_model_full _,
      (A.integral_model_full_eq (fun i j => W i j ^ 2)).trans_le ht.integral_le⟩
  exact hi.of_le (h.data.model.measurable.mul ((A.measurable_full W).aemeasurable.pow_const 2))
    (Eventually.of_forall fun z => mul_nonneg (A.model_pos z).le (sq_nonneg _))
    (Eventually.of_forall fun z =>
      mul_le_mul_of_nonneg_left (A.full_sq_le W z) (A.model_pos z).le)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace Ω'] [MeasurableSingletonClass Ω'] in
/-- Pointwise fourth moment input, useful for finite-volume estimates valid
for every external field. -/
theorem erased_fourth_le (h4 : ∀ᵐ b ∂ρ, A.erased (fun i j => W i j ^ 4) b ≤ K) :
    (∫ b, A.erased (fun i j => W i j ^ 4) b ∂ρ) ≤ K := by
  exact (integral_mono_ae (A.integrable_erased _) (integrable_const K) h4).trans_eq
    (by simp)

end UniqueCFT.Erasure.Experiment
end
