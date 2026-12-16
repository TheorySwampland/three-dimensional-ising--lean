module

public import UniqueCFT.Observation.Erasure.Screen
public import UniqueCFT.Observation.FiniteDifference.Covariance

/-!
Pointwise inputs for the erasure comparison. In applications the erased
bound follows for every frozen external field from a geometric hitting
estimate. On the data side we integrate against the actual input density.
-/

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

variable {A} {H M : Ω → Ω' → ℝ}

private theorem moments_mono {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
      {a L : ℝ} (hK : K ≤ L) (h : Moments μ f a K) : Moments μ f a L :=
    ⟨h.positive, h.measurable, fun q hq hq' => (h.bound q hq hq').mono hK⟩

omit [BorelSpace E] [IsProbabilityMeasure ρ] [MeasurableSingletonClass Ω]
    [MeasurableSingletonClass Ω'] in
theorem Estimates.mono {L : ℝ} (h : A.Estimates ρ g p K) (hK : K ≤ L) :
    A.Estimates ρ g p L := by
  exact ⟨h.order, h.constant.trans hK, h.input,
    ⟨moments_mono hK h.data.input, moments_mono hK h.data.model⟩, moments_mono hK h.overlap⟩

theorem Estimates.hit_le_mass_ae (h : A.Estimates ρ g p K) {C : ℝ} (hC : 1 ≤ C)
    (hH : ∀ i j, 0 ≤ H i j) (hH' : ∀ i j, H i j ≤ 1) (hM : ∀ i j, 0 ≤ M i j)
    (h4 : ∀ᵐ b ∂ρ, A.erased (fun i j => M i j ^ 4) b ≤ K)
    (hh : ∀ᵐ b ∂ρ, A.erased H b ≤ C * A.erased M b) :
    (∫ z, g z * A.full H z ∂ρ.prod (stdGaussian E)) ≤
      (K ^ 2 * (C * K ^ 2)) *
        (∫ z, g z * A.full M z ∂ρ.prod (stdGaussian E)) ^ (rate p ^ 4) := by
  refine h.hit_le_mass hC hH hH' hM (erased_fourth_le h4) ?_
  rw [← integral_const_mul]
  exact integral_mono_ae (A.integrable_erased H) ((A.integrable_erased M).const_mul C) hh

/-- Comparison under the actual data law. An arbitrary measurable cost can
replace the full mass if it bounds that mass almost everywhere. -/
theorem Estimates.hit_le_cost (h : A.Estimates ρ g p K) {C : ℝ} (hC : 1 ≤ C)
    (hH : ∀ i j, 0 ≤ H i j) (hH' : ∀ i j, H i j ≤ 1) (hM : ∀ i j, 0 ≤ M i j)
    (h4 : ∀ᵐ b ∂ρ, A.erased (fun i j => M i j ^ 4) b ≤ K)
    (hh : ∀ᵐ b ∂ρ, A.erased H b ≤ C * A.erased M b)
    {F : B × E → ℝ}
    (hi : Integrable F (densityMeasure (ρ.prod (stdGaussian E)) g))
    (hf : ∀ᵐ z ∂densityMeasure (ρ.prod (stdGaussian E)) g, A.full M z ≤ F z) :
    (∫ z, A.full H z ∂densityMeasure (ρ.prod (stdGaussian E)) g) ≤
      (K ^ 2 * (C * K ^ 2)) *
        (∫ z, F z ∂densityMeasure (ρ.prod (stdGaussian E)) g) ^ (rate p ^ 4) := by
  have he := h.hit_le_mass_ae hC hH hH' hM h4 hh
  rw [h.input.integral_densityMeasure]
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (by have := h.constant; positivity))
  have hm := (h.input.integrable_densityMeasure_iff _).mpr
    (A.integrable_weight_full M h.input.integrable)
  have hle := integral_mono_ae hm hi hf
  rw [h.input.integral_densityMeasure] at hle
  exact Real.rpow_le_rpow
    (integral_nonneg_of_ae (h.input.positive.mono fun z hz =>
      mul_nonneg hz.le (A.full_nonneg M hM z))) hle (by positivity)

end UniqueCFT.Erasure.Experiment
end
