module

public import UniqueCFT.Lattice.ExternalField.BandMeasurable
public import UniqueCFT.Lattice.Contact.HitField

/-!
# Averaging band costs and terminal hits

One distribution of the full real field determines all terminal hit
probabilities. Contract the inner surface only after fixing that law.
No independence or Gaussian hypothesis is used in this averaging step.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack
open IsingI.BoxHit (density)
open Erasure Observation MeasureTheory Filter

variable {D : Finset Site} (o : Site) (r : ℕ) (μ : Measure (↥D → ℝ))

/-- The random field seen on the graph with the inner surface wired. -/
def bandLaw : Measure (Option ↥D → ℝ) := μ.map (contractField (surface D o r))

theorem bandLaw_probability [IsProbabilityMeasure μ] : IsProbabilityMeasure (bandLaw o r μ) :=
  by
    constructor
    rw [bandLaw, Measure.map_apply (measurable_contractField _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

/-- Image of the observed sites under the wiring map. -/
def patchTarget (D : Finset Site) (o : Site) (r t s : ℕ) (p : ↥D) : Finset (Option ↥D) :=
  (surfacePatch D o t s p).image (contractVertex (surface D o r))

theorem fieldHit_bandLaw (J : Finset ↥D) :
    fieldHit (bandGraph D o r) none (bandLaw o r μ) (J.image (contractVertex (surface D o r))) =
      ∫ g, bandHit D o r g J ∂μ :=
  fieldHit_map _ _ μ (measurable_contractField _) _

theorem integrable_bandHit [IsFiniteMeasure μ] (J : Finset ↥D) :
    Integrable (fun g => bandHit D o r g J) μ := by
  have hm := (measurable_opposite (coupling (bandGraph D o r)) none
    (hit (bandGraph D o r) none (J.image (contractVertex (surface D o r))))).comp
      (measurable_contractField (surface D o r))
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun g => ?_)
  have hn : 0 ≤ bandHit D o r g J :=
    Mixture.pairMean_nonneg _ _ _ (pinnedLaw_nonneg _ _ _ _) (pinnedLaw_nonneg _ _ _ _)
      (hit_nonneg _ _ _)
  change ‖bandHit D o r g J‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  exact Mixture.pairMean_le_one _ _ _ (pinnedLaw_nonneg _ _ _ _) (pinnedLaw_sum _ _ _ _)
    (pinnedLaw_nonneg _ _ _ _) (pinnedLaw_sum _ _ _ _) (hit_le_one _ _ _)

/-- Annealed single-surface estimate with the hit probabilities measured
under the common field law of the contracted graph. -/
theorem exists_mean_bandCost_le_hit (ν : CriticalState) (k : ℕ) (hk : 0 < k) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 0 < C ∧
    ∀ (D : Finset Site) (o : Site) (μ : Measure (↥D → ℝ)) [IsFiniteMeasure μ]
      (r t R s : ℕ), r < t → 0 < s → b * s ≤ R - t → R ≤ k * (R - t) →
    ∀ P : Finset ↥D, SurfaceNet D o t s P →
      (∫ g, bandCost D o r R g ∂μ) ≤ C * Real.sqrt (density ν R / density ν s) *
        ∑ p ∈ P, fieldHit (bandGraph D o r) none (bandLaw o r μ) (patchTarget D o r t s p) := by
  obtain ⟨b, C, hb, hC, h⟩ := exists_bandCost_le_hit ν k hk
  refine ⟨b, C, hb, hC, ?_⟩
  intro D o μ _ r t R s hr hs hw ha P hP
  have ht : t < R := by
    have := (Nat.mul_pos hb hs).trans_le hw
    omega
  let F := fun p g => bandHit D o r g (surfacePatch D o t s p)
  have hi : ∀ p ∈ P, Integrable (F p) μ := fun p _ => integrable_bandHit o r μ _
  have hi' := (integrable_finsetSum P hi).const_mul (C * Real.sqrt (density ν R / density ν s))
  have hu := integral_mono (integrable_bandCost o (hr.trans ht) μ) hi'
    (fun g => h D o g r t R s hr hs hw ha P hP)
  rw [integral_const_mul, integral_finsetSum P hi] at hu
  simpa only [patchTarget, fieldHit_bandLaw, F] using hu

end UniqueCFT.Mixing
end
