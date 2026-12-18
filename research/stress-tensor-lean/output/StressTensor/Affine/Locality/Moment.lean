module

public import StressTensor.Affine.Locality.Change
public import StressTensor.Affine.Posterior.Order

/-! Pull the true input and inverse model moments to a common exterior
space. Both hold with the same constant, regardless of the two masks. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open Filter MeasureTheory ProbabilityTheory QFTModel.Ising3D
open UniqueCFT.Observation UniqueCFT.Observation.Mixture UniqueCFT.Overlap

def Dose (ν : CriticalState) (s : ℕ) (d : ℝ) (b : Site → ℝ) :=
  ∀ i, b i ^ 2 ≤ d / varianceScale ν s

/-- Moment bounds for one fixed physical patch radius l. -/
structure Moment (ν : CriticalState) (s : ℕ) (d l K : ℝ) : Prop where
  direct : ∀ (D : Finset Site) (b : Site → ℝ), Dose ν s d b → ∀ o : Site,
    let B := Norm.patch D s l o
    RpowBound ((Norm.outerLaw ν D b B Finset.univ).prod (stdGaussian (Space D)))
      (conditionalDensity (Norm.outerPrior ν D b B) (Norm.innerSignal D b B)) 8 K
  inverse : ∀ (D : Finset Site) (b : Site → ℝ), Dose ν s d b →
    ∀ (o : Site) (T : Finset ↥D),
      let B := Norm.patch D s l o
      RpowBound ((Norm.outerLaw ν D b B T).prod (stdGaussian (Space D)))
        (conditionalDensity (Norm.outerPrior ν D b B) (Norm.innerSignal D b B)) (-16) K

theorem moment_of_order {ν : CriticalState} {d δ l K : ℝ}
    (h : Posterior.MaskOrder ν d 8 16 δ K) (hl : 0 < l) (hδ : l ≤ δ) :
    ∀ᶠ s : ℕ in atTop, Moment ν s d l K := by
  have hs : ∀ᶠ s : ℕ in atTop, 1 ≤ l * s := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / l))]
      with s h₁
    exact (div_le_iff₀' hl).mp h₁
  filter_upwards [h, hs] with s h0 h1
  refine ⟨?_, fun D b hb o T => (h0 D b hb l hl hδ h1 o T).2⟩
  intro D b hb o
  have he (x : Space D) : select Finset.univ x 0 = x := by ext; simp
  simpa only [he] using!
    (h0 D b hb l hl hδ h1 o Finset.univ).1

variable {ν : CriticalState} {s : ℕ} {d l K : ℝ} {D : Finset Site}
    {b : Site → ℝ} {T : Finset ↥D} {o : Site}
    {X : Type*} [MeasurableSpace X] {ρ : Measure X} {U : X → Space D}

section Pull
local notation "B" => Norm.patch D s l o

theorem pull_conditional [IsProbabilityMeasure ρ] {A p : ℝ}
    (hU : MeasurePreserving U ρ (Norm.outerLaw ν D b B T))
    (hp : RpowBound ((Norm.outerLaw ν D b B T).prod (stdGaussian (Space D)))
      (conditionalDensity (Norm.outerPrior ν D b B) (Norm.innerSignal D b B)) p A) :
    RpowBound (ρ.prod (stdGaussian (Space D)))
      (conditionalDensity (Norm.outerPrior ν D b B ∘ U) (Norm.innerSignal D b B)) p A := by
  let : IsProbabilityMeasure (Norm.outerLaw ν D b B T) := Local.probability_report (prior ν D) (fun ω => select B 0 (select T (signal D b ω) 0))
    (prior_nonneg ν D) (prior_total ν D)
  have h := pull_moment (hU.prod (MeasurePreserving.id (stdGaussian (Space D))))
    (measurable_conditionalDensity (Norm.outerPrior ν D b B) (Norm.innerSignal D b B)
      (measurable_posterior _ _)) hp
  exact h

end Pull

theorem conditional_input [IsProbabilityMeasure ρ] (ν : CriticalState) (b : Site → ℝ)
    (B : Finset ↥D) (hU : Measurable U) :
    let Q := conditionalDensity (Norm.outerPrior ν D b B ∘ U) (Norm.innerSignal D b B)
    IsDensity (ρ.prod (stdGaussian (Space D))) Q ∧ Measurable Q ∧ ∀ z, 0 < Q z := by
  have hm (i) : Measurable (fun x => Norm.outerPrior ν D b B (U x) i) :=
    (measurable_posterior _ _ i).comp hU
  have hh (x i) : 0 ≤ Norm.outerPrior ν D b B (U x) i :=
    posterior_nonneg _ _ (prior_nonneg ν D) (prior_total ν D) (U x) i
  have h1 (x) : ∑ i, Norm.outerPrior ν D b B (U x) i = 1 :=
    sum_posterior _ _ (prior_nonneg ν D) (prior_total ν D) _
  exact ⟨isDensity_conditionalDensity ρ _ _ hm hh h1,
    measurable_conditionalDensity _ _ hm, fun z => density_pos _ _ (hh _) (h1 _) z.2⟩

end StressTensor.Affine.Locality
end
