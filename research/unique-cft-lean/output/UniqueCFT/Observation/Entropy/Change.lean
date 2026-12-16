module

public import UniqueCFT.Observation.Entropy.Conditional
public import UniqueCFT.Observation.Entropy.UpperLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Passing from second moment estimates on local conditional densities
to upper limits of logarithmic changes under the actual input law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory Filter

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
variable {l : Filter ι} {Γ : ∀ i, Measure (Ω i)} {u v g : ∀ i, Ω i → ℝ}
variable {δ D p K : ℝ}

/-- The two tested conditional densities need inverse moments. The actual
input density needs only a positive moment. -/
structure LocalMoments {A : Type*} [MeasurableSpace A] (ρ : Measure A)
    (U V G : A → ℝ) (p K : ℝ) : Prop where
  first : IsDensity ρ U
  last : IsDensity ρ V
  input : IsDensity ρ G
  first_inv : RpowBound ρ U (-p) K
  last_inv : RpowBound ρ V (-p) K
  input_pos : RpowBound ρ G p K

/-- It suffices to bound the integrals of the squared density differences
at every strictly larger radius. -/
theorem LimL2Bound.of_density_integral (hD : 0 ≤ D)
    (hd : ∀ᶠ i in l, IsDensity (Γ i) (u i) ∧ IsDensity (Γ i) (v i))
    (hi : ∀ᶠ i in l, Integrable (fun x => (v i x - u i x) ^ 2) (Γ i))
    (hb : ∀ d > D, ∀ᶠ i in l, (∫ x, (v i x - u i x) ^ 2 ∂Γ i) ≤ d ^ 2) :
    LimL2Bound l Γ (fun i x => v i x - u i x) D := by
  intro d h
  filter_upwards [hd, hi, hb d h] with i he hf hg
  have hm := he.2.integrable.aemeasurable.sub he.1.integrable.aemeasurable
  exact L2Bound.of_integral_le (memLp_two_iff_integrable_sq hm.aestronglyMeasurable |>.mpr hf)
    (hD.trans h.le) hg

/-- The local passage from the density estimate (4) to the log estimate
(3) is uniform in the microscopic index. -/
theorem LimL2Bound.log_density_change [∀ i, IsProbabilityMeasure (Γ i)]
    (h : LimL2Bound l Γ (fun i x => v i x - u i x) D)
    (hδ : 0 < δ) (hδ' : δ < 1) (hp : 4 / δ ≤ p) (hD : 0 ≤ D)
    (hm : ∀ᶠ i in l, LocalMoments (Γ i) (u i) (v i) (g i) p K) :
    LimL2Bound l (fun i => densityMeasure (Γ i) (g i))
      (fun i x => Real.log (v i x) - Real.log (u i x))
      (logMomentFactor δ (1 + K) * D ^ (1 - δ)) := by
  apply h.transform (φ := fun d => logMomentFactor δ (1 + K) * d ^ (1 - δ))
    (continuous_const.mul (Real.continuous_rpow_const (sub_nonneg.mpr hδ'.le))).continuousAt
  filter_upwards [hm] with i hi
  intro d hd hL
  have h₀ := hD.trans hd.le
  have hb := LogMomentBound.of_high_moments hδ hδ' hp h₀ hi.first hi.last hi.input
    hi.first_inv hi.last_inv hi.input_pos hL.memLp.integrable_sq hL.integral_le
  exact hb.l2Bound hi.first hi.last hi.input
    (mul_nonneg (logMomentFactor_nonneg hδ' _) (Real.rpow_nonneg h₀ _))

/-- In particular, convergence in density L² suffices for a vanishing log
error, including for a family of input laws distinct from both models. -/
theorem LimL2Bound.log_density_zero [∀ i, IsProbabilityMeasure (Γ i)]
    (h : LimL2Bound l Γ (fun i x => v i x - u i x) 0)
    (hδ : 0 < δ) (hδ' : δ < 1) (hp : 4 / δ ≤ p)
    (hm : ∀ᶠ i in l, LocalMoments (Γ i) (u i) (v i) (g i) p K) :
    LimL2Bound l (fun i => densityMeasure (Γ i) (g i))
      (fun i x => Real.log (v i x) - Real.log (u i x)) 0 := by
  simpa only [Real.zero_rpow (sub_pos.mpr hδ').ne', mul_zero] using
    h.log_density_change hδ hδ' hp le_rfl hm

/-- Pull the estimate back from the conditional coordinates to the full
input space. This allows a different splitting at each step of the path. -/
theorem LimL2Bound.log_density_change_joint [∀ i, IsProbabilityMeasure (Γ i)]
    (h : LimL2Bound l Γ (fun i x => v i x - u i x) D)
    (hδ : 0 < δ) (hδ' : δ < 1) (hp : 4 / δ ≤ p) (hD : 0 ≤ D)
    (hm : ∀ᶠ i in l, LocalMoments (Γ i) (u i) (v i) (g i) p K)
    {Ω' : ι → Type*} [∀ i, MeasurableSpace (Ω' i)] {Γ' : ∀ i, Measure (Ω' i)}
    {T : ∀ i, Ω' i → Ω i} {q u' v' : ∀ i, Ω' i → ℝ}
    (ht : ∀ᶠ i in l, MeasurePreserving (T i) (Γ' i) (densityMeasure (Γ i) (g i)))
    (hq : ∀ᶠ i in l, ∀ᵐ x ∂Γ' i, 0 < q i x)
    (hU : ∀ᶠ i in l, ∀ᵐ x ∂Γ' i, u' i x = q i x * u i (T i x))
    (hV : ∀ᶠ i in l, ∀ᵐ x ∂Γ' i, v' i x = q i x * v i (T i x)) :
    LimL2Bound l Γ' (fun i x => Real.log (v' i x) - Real.log (u' i x))
      (logMomentFactor δ (1 + K) * D ^ (1 - δ)) := by
  apply h.transform (φ := fun d => logMomentFactor δ (1 + K) * d ^ (1 - δ))
    (continuous_const.mul (Real.continuous_rpow_const (sub_nonneg.mpr hδ'.le))).continuousAt
  filter_upwards [hm, ht, hq, hU, hV] with i hi hT hq' hu' hv'
  intro d hd hL
  have h₀ := hD.trans hd.le
  have hb := LogMomentBound.of_high_moments hδ hδ' hp h₀ hi.first hi.last hi.input
    hi.first_inv hi.last_inv hi.input_pos hL.memLp.integrable_sq hL.integral_le
  exact hb.pullback_of_factor hi.first hi.last hi.input
    (mul_nonneg (logMomentFactor_nonneg hδ' _) (Real.rpow_nonneg h₀ _)) hT hq' hu' hv'

end UniqueCFT.Observation
end
