module

public import UniqueCFT.Observation.Erasure.Holder
import Mathlib.Tactic.Ring

/-!
Transfer of a hit probability and a normalized cluster mass between the
full-data and erased experiments. The hit is bounded by one. The mass may
be unbounded and needs only an erased fourth moment.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open MeasureTheory Real Filter UniqueCFT.Observation

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {g d f t m : X → ℝ} {p K : ℝ}

theorem Moments.of_bounds [IsProbabilityMeasure μ] (hm : AEMeasurable f μ)
    (hf : ∀ᵐ x ∂μ, 0 < f x) (h1 : RpowBound μ f p K) (h2 : RpowBound μ f (-p) K) :
    Moments μ f p (1 + K) := by
  refine ⟨hf, hm, fun q hq hq' => ?_⟩
  have hn := hf.mono fun _ h => h.le
  rcases le_total 0 q with h | h
  · exact Bound.of_rpow (h1.weaken_exponent hm hf (Or.inl ⟨h, hq'⟩)) hn
  · exact Bound.of_rpow (h2.weaken_exponent hm hf (Or.inr ⟨hq, h⟩)) hn

/-- The two likelihoods on the data side. Only the input is a density.
The model weight is the product of the two pinned likelihoods. -/
structure DataMoments (μ : Measure X) (g d : X → ℝ) (p K : ℝ) : Prop where
  input : Moments μ g (4 * p) K
  model : Moments μ d (4 * p) K

theorem DataMoments.of_densities [IsProbabilityMeasure μ] {u v : X → ℝ}
    (hg : IsDensity μ g) (hu : IsDensity μ u) (hv : IsDensity μ v)
    (hg₁ : RpowBound μ g (4 * p) K) (hg₂ : RpowBound μ g (-(4 * p)) K)
    (hu₁ : RpowBound μ u (8 * p) K) (hu₂ : RpowBound μ u (-(8 * p)) K)
    (hv₁ : RpowBound μ v (8 * p) K) (hv₂ : RpowBound μ v (-(8 * p)) K) :
    DataMoments μ g (fun x => u x * v x) p (1 + K) :=
  ⟨Moments.of_density hg hg₁ hg₂, (Moments.of_density hu hu₁ hu₂).mul
    (Moments.of_density hv hv₁ hv₂) (by linarith)⟩

/-- Change weight for a bounded hit test. -/
theorem DataMoments.event_le (h : DataMoments μ g d p K)
    (hp : 1 < p) (hK : 1 ≤ K) (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (hf' : ∀ᵐ x ∂μ, f x ≤ 1)
    (hm : AEMeasurable f μ) (hi : Integrable (fun x => d x * f x) μ) :
    (∫ x, g x * f x ∂μ) ≤ K * (∫ x, d x * f x ∂μ) ^ rate p :=
  integral_event_le hp hK h.input.positive h.model.positive hf hf' hm hi
    (h.input.power_product h.model (by linarith) (by linarith) (by linarith) (by linarith))

theorem DataMoments.symm (h : DataMoments μ g d p K) : DataMoments μ d g p K :=
  ⟨h.model, h.input⟩

/-- Change weight in the reverse direction for the posterior mass. A
weighted second moment replaces the boundedness of an event test. -/
theorem DataMoments.mass_le (h : DataMoments μ g d p K)
    (hp : 1 < p) (hK : 1 ≤ K) (hf : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hm : AEMeasurable f μ) (hi : Integrable (fun x => g x * f x) μ)
    (h2 : Bound μ (fun x => d x * f x ^ 2) K) :
    (∫ x, d x * f x ∂μ) ≤ K * (∫ x, g x * f x ∂μ) ^ rate p := by
  apply integral_test_le hp hK h.model.positive h.input.positive hf hi
  exact h2.weighted_product
    (h.model.power_product h.input (by linarith) (by linarith) (by linarith) (by linarith))
    h.model.positive h.input.positive hf hm h.model.measurable h.input.measurable

/-- Gain a power on a hit probability under the exponential overlap tilt. -/
theorem Moments.tilt_event (h : Moments μ t (2 * p) K)
    (hp : 1 < p) (hK : 1 ≤ K) (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (hf' : ∀ᵐ x ∂μ, f x ≤ 1)
    (hi : Integrable f μ) :
    (∫ x, t x * f x ∂μ) ≤ K * (∫ x, f x ∂μ) ^ rate p := by
  have h1 : ∀ᵐ _ ∂μ, (0 : ℝ) < 1 := Eventually.of_forall fun _ => zero_lt_one
  have hb := h.bound p (by linarith) (by linarith)
  simpa only [one_mul] using integral_event_le hp hK h.positive h1 hf hf' hi.aemeasurable
    (by simpa only [one_mul] using hi) (by simpa only [Real.one_rpow, mul_one] using hb)

/-- Recover an erased event probability under the inverse tilt. -/
theorem Moments.untilt_event (h : Moments μ t (2 * p) K)
    (hp : 1 < p) (hK : 1 ≤ K) (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (hf' : ∀ᵐ x ∂μ, f x ≤ 1)
    (hm : AEMeasurable f μ) (hi : Integrable (fun x => t x * f x) μ) :
    (∫ x, f x ∂μ) ≤ K * (∫ x, t x * f x ∂μ) ^ rate p := by
  have h1 : ∀ᵐ _ ∂μ, (0 : ℝ) < 1 := Eventually.of_forall fun _ => zero_lt_one
  have hb := h.bound (1 - p) (by linarith) (by linarith)
  simpa only [one_mul] using integral_event_le hp hK h1 h.positive hf hf' hm hi
    (by simpa only [Real.one_rpow, one_mul] using hb)

/-- The erased fourth moment controls the tilted second moment. -/
theorem Moments.tilt_square (h : Moments μ t (2 * p) K)
    (hp : 1 < p) (h4 : Bound μ (fun x => m x ^ 4) K) :
    Bound μ (fun x => t x * m x ^ 2) K := by
  have ht : Bound μ (fun x => t x ^ 2) K := by
    simpa only [Real.rpow_two] using h.bound 2 (by linarith) (by linarith)
  exact Bound.mul_of_square ht (by simpa only [← pow_mul] using h4)
    (h.positive.mono fun _ hx => hx.le) (Eventually.of_forall fun _ => sq_nonneg _)

/-- Recover the erased expected mass from the overlap-tilted mass. -/
theorem Moments.untilt_mass [IsProbabilityMeasure μ] (h : Moments μ t (2 * p) K)
    (hp : 1 < p) (hK : 1 ≤ K) (hm : ∀ᵐ x ∂μ, 0 ≤ m x)
    (hi : Integrable (fun x => t x * m x) μ) (h4 : Bound μ (fun x => m x ^ 4) K) :
    (∫ x, m x ∂μ) ≤ K * (∫ x, t x * m x ∂μ) ^ rate p := by
  have h1 : ∀ᵐ _ ∂μ, (0 : ℝ) < 1 := Eventually.of_forall fun _ => zero_lt_one
  have h2 : Bound μ (fun x => m x ^ 2) K := by
    have h' : Bound μ (fun x => (m x ^ 2) ^ 2) K := by simpa only [← pow_mul] using h4
    have h'' : Bound μ (fun _ => (1 : ℝ) ^ 2) K := by simpa using Bound.one (μ := μ) hK
    simpa only [mul_one] using Bound.mul_of_square h' h''
      (Eventually.of_forall fun _ => sq_nonneg _) (h1.mono fun _ hx => hx.le)
  have h3 := h.power_square (q := 1 - p) (by linarith) (by linarith)
  have hb := Bound.mul_of_square h2 h3 hm
    (h.positive.mono fun _ hx => Real.rpow_nonneg hx.le _)
  simpa only [one_mul] using integral_test_le hp hK h1 h.positive hm hi
    (by simpa only [Real.one_rpow, one_mul] using hb)

end UniqueCFT.Erasure
end
