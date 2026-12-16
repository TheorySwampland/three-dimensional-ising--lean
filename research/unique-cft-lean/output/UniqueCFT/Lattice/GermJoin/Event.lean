module

public import UniqueCFT.Lattice.GermJoin.Separated
public import UniqueCFT.Entropy.Planar.Nested.Events
public import UniqueCFT.Entropy.Kosaki.GermComplex

/-! Consequences of local generation for fields. Local generation
itself is phrased in real L² and implies statements about events up
to null sets without changing the underlying ambient sigma algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open MeasureTheory Metric Set Entropy.Kosaki Entropy.Planar
open Narrow (CurveCover)
open QFTModel.Ising3D

def LocallyGenerated (μ : FieldLaw) : Prop :=
  ∀ (m : FieldRecord) {U Γ : Set ℂ}, CurveCover (frontier U) → CurveCover Γ →
    (∀ x ∈ interior U \ Γ, ∃ d : ℝ, 0 < d ∧ localGerm (ball x d) ≤ m.val) →
      lpMeas ℝ ℝ (localGerm U) 2 μ.toMeasure ≤ lpMeas ℝ ℝ m.val 2 μ.toMeasure

variable {μ : FieldLaw} {U V Γ : Set ℂ}

theorem LocallyGenerated.events (h : LocallyGenerated μ) (m : FieldRecord)
    (hb : CurveCover (frontier U)) (hΓ : CurveCover Γ)
    (hloc : ∀ x ∈ interior U \ Γ, ∃ d : ℝ, 0 < d ∧ localGerm (ball x d) ≤ m.val)
    (s : Set TemperedField) (hs : MeasurableSet[localGerm U] s) :
    ∃ t, MeasurableSet[m.val] t ∧ s =ᵐ[μ.toMeasure] t := by
  have hh : JointEvents μ.toMeasure (localGerm U) m.val m.val := by
    apply JointEvents.of_lpMeas _ (localGerm_le _)
    rw [sup_idem]
    exact complex_lpMeas_le (h m hb hΓ hloc)
  obtain ⟨t, ht, he⟩ := hh s hs
  rw [sup_idem] at ht
  exact ⟨t, ht, he⟩

/-- A seam with a finite curve cover cannot provide extra information
when added to the observed region. -/
theorem LocallyGenerated.union_curve_le (h : LocallyGenerated μ)
    (hb : CurveCover (frontier U)) (hc : IsClosed Γ) (hΓ : CurveCover Γ) :
    lpMeas ℝ ℝ (localGerm (U ∪ Γ)) 2 μ.toMeasure ≤ lpMeas ℝ ℝ (localGerm U) 2 μ.toMeasure := by
  have hu : CurveCover (frontier (U ∪ Γ)) :=
    (hb.union hΓ).mono ((frontier_union_subset _ _).trans
      (union_subset_union inter_subset_left (inter_subset_right.trans hc.frontier_subset)))
  apply h ⟨localGerm U, localGerm_le U⟩ hu hΓ
  intro x hx
  have hn := Filter.inter_mem (mem_interior_iff_mem_nhds.mp hx.1) (hc.isOpen_compl.mem_nhds hx.2)
  obtain ⟨d, hd, ht⟩ := Metric.mem_nhds_iff.mp hn
  exact ⟨d, hd, localGerm_mono fun y hy => (ht hy).1.resolve_right (ht hy).2⟩

/-- Splitting U at V requires no separation between the two records.
No independence of adjacent pieces is asserted. -/
theorem LocallyGenerated.split (h : LocallyGenerated μ)
    (hu : CurveCover (frontier U)) (hv : CurveCover (frontier V)) :
    JointEvents μ.toMeasure (localGerm U) (localGerm (U \ V)) (localGerm (U ∩ V)) := by
  refine JointEvents.of_lpMeas (complex_lpMeas_le ?_) (localGerm_le _)
  apply h ⟨_, sup_le (localGerm_le _) (localGerm_le _)⟩ hu hv
  intro x hx
  obtain ⟨d, hd, hU⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx.1)
  by_cases hV : x ∈ closure V
  · have hi : x ∈ interior V := by_contra fun hn => hx.2 ⟨hV, hn⟩
    obtain ⟨e, he, hV⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
    refine ⟨min d e, lt_min hd he, le_sup_of_le_right (localGerm_mono ?_)⟩
    exact fun _ hy => ⟨hU (ball_subset_ball (min_le_left _ _) hy),
      hV (ball_subset_ball (min_le_right _ _) hy)⟩
  · obtain ⟨e, he, hv⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hV)
    refine ⟨min d e, lt_min hd he, le_sup_of_le_left (localGerm_mono ?_)⟩
    exact fun _ hy => ⟨hU (ball_subset_ball (min_le_left _ _) hy),
      fun hz => hv (ball_subset_ball (min_le_right _ _) hy) (subset_closure hz)⟩

end UniqueCFT.Coupling
end
