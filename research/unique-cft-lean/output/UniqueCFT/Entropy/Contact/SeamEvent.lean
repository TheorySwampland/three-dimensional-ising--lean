module

public import UniqueCFT.Entropy.Contact.SeamProjection
public import UniqueCFT.Entropy.Planar.Multiplier

/-! The events whose multiplication projections are contained in a
fixed von Neumann algebra form a sigma algebra. Countable intersections
are obtained by testing fixed vectors simultaneously. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Set

variable {α : Type*} {m n : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [Fact (m ≤ m₀)] {s t : Set α}
    {T : VonNeumannAlgebra (Space m μ)}

variable (μ) in
/-- The orthogonal projection on vectors supported in s. -/
def eventOp (hs : MeasurableSet[m] s) : Space m μ →L[ℂ] Space m μ :=
  (RecordBound.indicator_one (μ := μ) hs).op

theorem eventOp_ae (hs : MeasurableSet[m] s) (x : Space m μ) :
    (eventOp μ hs x).val =ᵐ[μ] s.indicator x.val := by
  filter_upwards [(RecordBound.indicator_one (μ := μ) hs).op_ae x] with ω h
  refine h.trans ?_
  by_cases hω : ω ∈ s <;> simp [hω]

theorem eventOp_fixed (hs : MeasurableSet[m] s) (x : Space m μ) :
    eventOp μ hs x = x ↔ ∀ᵐ ω ∂μ, ω ∉ s → x.val ω = 0 := by
  constructor
  · intro hx
    have h := eventOp_ae hs x
    rw [hx] at h
    filter_upwards [h] with ω hω
    exact fun hn => hω.trans (indicator_of_notMem hn _)
  · intro hx
    apply eq_of_ae
    filter_upwards [eventOp_ae hs x, hx] with ω hω hx'
    by_cases hn : ω ∈ s
    · exact hω.trans (indicator_of_mem hn _)
    · exact hω.trans ((indicator_of_notMem hn _).trans (hx' hn).symm)

theorem eventOp_projection (μ : Measure α) (hs : MeasurableSet[m] s) :
    IsStarProjection (eventOp μ hs) := by
  refine ⟨?_, (RecordBound.indicator_one (μ := μ) hs).selfAdjoint⟩
  change eventOp μ hs * eventOp μ hs = eventOp μ hs
  apply ContinuousLinearMap.ext
  intro x
  apply (eventOp_fixed hs _).mpr
  filter_upwards [eventOp_ae hs x] with ω hω
  exact fun hn => hω.trans (indicator_of_notMem hn _)

theorem eventOp_compl (μ : Measure α) (hs : MeasurableSet[m] s) :
    eventOp μ hs.compl = 1 - eventOp μ hs := by
  apply operator_ext
  intro x
  filter_upwards [eventOp_ae hs.compl x, eventOp_ae hs x,
    Lp.coeFn_sub x.val (eventOp μ hs x).val] with ω hc hω hsub
  refine hc.trans (Eq.trans ?_ hsub.symm)
  by_cases h : ω ∈ s <;> simp [h, hω]

theorem eventOp_congr (hs : MeasurableSet[m] s) (ht : MeasurableSet[m] t)
    (h : s =ᵐ[μ] t) : eventOp μ hs = eventOp μ ht := by
  apply operator_ext
  intro x
  filter_upwards [eventOp_ae hs x, eventOp_ae ht x, h] with ω hs' ht' he
  refine hs'.trans (Eq.trans ?_ ht'.symm)
  by_cases hx : ω ∈ s
  · rw [indicator_of_mem hx, indicator_of_mem (he.mp hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (mt he.mpr hx)]

theorem eventOp_iInter {ι : Type*} [Countable ι] {s : ι → Set α}
    (hs : ∀ i, MeasurableSet[m] (s i)) (ht : ∀ i, eventOp μ (hs i) ∈ T) :
    eventOp μ (MeasurableSet.iInter hs) ∈ T := by
  refine projection_mem_of_tests (E := fun i x => eventOp μ (hs i) x = x)
    (eventOp_projection _ _) ?_ (fun i => ⟨_, ht i, 1, one_mem _, fun _ => Iff.rfl⟩)
  intro x
  simp only [eventOp_fixed]
  constructor
  · intro h i
    filter_upwards [h] with ω hω
    exact fun hn => hω (fun hmem => hn (mem_iInter.mp hmem i))
  · intro h
    filter_upwards [ae_all_iff.mpr h] with ω hω
    intro hn
    obtain ⟨i, hi⟩ := not_forall.mp (mt mem_iInter.mpr hn)
    exact hω i hi

/-- The maximal subrecord whose event projections belong to T. -/
@[instance_reducible] def eventSpace (T : VonNeumannAlgebra (Space m μ)) : MeasurableSpace α where
  MeasurableSet' s := ∃ hs : MeasurableSet[m] s, eventOp μ hs ∈ T
  measurableSet_empty := by
    have he : eventOp μ (@MeasurableSet.empty α m) = 0 := by
      apply operator_ext
      intro x
      refine (eventOp_ae (@MeasurableSet.empty α m) x).trans ?_
      simp only [indicator_empty]
      exact (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ)).symm
    exact ⟨@MeasurableSet.empty α m, he.symm ▸ zero_mem T⟩
  measurableSet_compl s h := by
    obtain ⟨hs, ht⟩ := h
    exact ⟨hs.compl, (eventOp_compl μ hs).symm ▸ sub_mem (one_mem T) ht⟩
  measurableSet_iUnion f h := by
    choose hs ht using h
    have hh : eventOp μ (MeasurableSet.iInter (fun i => (hs i).compl)) ∈ T := by
      apply eventOp_iInter
      intro i
      rw [eventOp_compl]
      exact sub_mem (one_mem T) (ht i)
    rw [← compl_compl (⋃ i, f i), compl_iUnion]
    refine ⟨(MeasurableSet.iInter fun i => (hs i).compl).compl, ?_⟩
    rw [eventOp_compl μ (MeasurableSet.iInter fun i => (hs i).compl)]
    exact sub_mem (one_mem T) hh

theorem le_eventSpace (hn : n ≤ m) (h : ∀ x ∈ readings m n μ, x ∈ T) : n ≤ eventSpace T := by
  intro s hs
  exact ⟨hn s hs, h _ ⟨_, RecordBound.indicator_one (hn s hs),
    (RecordBound.indicator_one hs).measurable, rfl⟩⟩

end UniqueCFT.Entropy.Planar
end
