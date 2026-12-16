module

public import UniqueCFT.Entropy.Planar.Split.WeightFinite
public import UniqueCFT.Entropy.Planar.Split.WeightLimit

/-!
# One bounded weight for every pair of events

The finite families of inner events form the directed set of the weak
limit. Each chosen event is present eventually, so all outer pairings
hold simultaneously for the limiting vector.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.SplitWeight

open MeasureTheory Filter Set
open scoped Classical Topology

variable {α : Type*} {E F Z : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {q : α → ℝ} {l r : ℝ}

theorem CellLaw.common (p : CellLaw μ E F Z q l r) :
    ∃ w, Admissible μ (E ⊔ F) l r w ∧
      ∀ s, MeasurableSet[E] s → Balanced μ Z q w s := by
  have : Fact (E ⊔ F ≤ m₀) := ⟨p.join_le⟩
  choose f hf hb using p.finite
  choose u hu hn he using fun I => (hf I).vector p.join_le p.upper
  obtain ⟨L,v,hL,ht⟩ := weak_point atTop hn
  have hv : v ∈ lpMeas ℝ ℝ (E ⊔ F) 2 μ := weak_mem hu ht
  refine ⟨v, ⟨mem_lpMeas_iff_aestronglyMeasurable.mp hv, weak_interval he ht hf⟩, ?_⟩
  intro s hs t ht'
  let a : Event E := ⟨s,hs⟩
  have ha : ∀ᶠ I : Finset (Event E) in (L : Filter _), a ∈ I :=
    ((eventually_ge_atTop ({a} : Finset (Event E))).filter_mono hL).mono
      fun _ h => h (Finset.mem_singleton.mpr rfl)
  refine tendsto_nhds_unique_of_eventuallyEq
    (weak_integral he ht p.weight _ ((p.right _ ht').inter (p.left _ hs))) tendsto_const_nhds ?_
  exact ha.mono fun I hI => hb I a hI t ht'

end UniqueCFT.Entropy.Planar.SplitWeight
end
