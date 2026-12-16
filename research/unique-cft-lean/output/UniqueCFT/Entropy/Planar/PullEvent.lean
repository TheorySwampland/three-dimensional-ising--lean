module

public import UniqueCFT.Entropy.Planar.Adapted
public import UniqueCFT.Entropy.Kosaki.GermSigma

/-! Event transport respects arbitrary generated records and countable
decreasing intersections. Representatives in the intersection are
obtained by the real indicator limit for the descending records. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Set

variable {α : Type*} {m n m' n' : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} {φ : α → α}

@[instance_reducible] def pullEvents (μ : Measure α) (m : MeasurableSpace α)
    (φ : α → α) : MeasurableSpace α where
  MeasurableSet' s := ∃ t, MeasurableSet[m] t ∧ φ ⁻¹' s =ᵐ[μ] t
  measurableSet_empty := ⟨∅,MeasurableSet.empty,Eventually.of_forall fun _ => Iff.rfl⟩
  measurableSet_compl _ h := by
    obtain ⟨t,ht,he⟩ := h
    exact ⟨tᶜ,ht.compl,he.mono fun _ hx => not_congr hx⟩
  measurableSet_iUnion f h := by
    choose t ht he using h
    refine ⟨⋃ j, t j,MeasurableSet.iUnion ht,?_⟩
    filter_upwards [ae_all_iff.mpr he] with x hx
    rw [mem_preimage,mem_iUnion,mem_iUnion]
    exact exists_congr hx

theorem adapted_iff : Adapted μ m n φ ↔ n ≤ pullEvents μ m φ := Iff.rfl

theorem Adapted.mono (h : Adapted μ m n φ) (hm : m ≤ m') (hn : n' ≤ n) :
    Adapted μ m' n' φ := by
  intro s hs
  obtain ⟨t,ht,he⟩ := h _ (hn _ hs)
  exact ⟨t,hm _ ht,he⟩

theorem Adapted.iInf {v : ℕ → MeasurableSpace α} (hv : Antitone v)
    (h : ∀ j, Adapted μ (v j) n φ) : Adapted μ (⨅ j, v j) n φ := by
  intro s hs
  let A := φ ⁻¹' s
  let a := A.indicator (fun _ => (1 : ℝ))
  have hf (j : ℕ) : AEStronglyMeasurable[v j] a μ := by
    obtain ⟨t,ht,he⟩ := h j s hs
    refine ⟨t.indicator (fun _ => (1 : ℝ)),stronglyMeasurable_const.indicator ht,?_⟩
    filter_upwards [he] with x hx
    unfold a
    by_cases hp : x ∈ A
    · rw [indicator_of_mem hp,indicator_of_mem (hx.mp hp)]
    rw [indicator_of_notMem hp,indicator_of_notMem (mt hx.mpr hp)]
  have hm := Kosaki.ae_measurable_iInf hv hf
  refine ⟨hm.mk a ⁻¹' {(1 : ℝ)}, hm.stronglyMeasurable_mk.measurable
    (MeasurableSet.singleton _),?_⟩
  filter_upwards [hm.ae_eq_mk] with x hx
  change x ∈ A ↔ hm.mk a x = 1
  rw [← hx]
  by_cases hp : x ∈ A <;> simp [a,hp]

end UniqueCFT.Entropy.Planar
end
