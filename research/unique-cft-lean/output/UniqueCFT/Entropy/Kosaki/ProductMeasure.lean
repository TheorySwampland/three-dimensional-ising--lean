module

public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-! Comparing arbitrary joint events using rectangle inequalities.
Approximation in the sum of the two finite measures keeps the same
constant, even if some rectangle masses are zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open MeasureTheory Set
open scoped ENNReal symmDiff Classical

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

private theorem rectangles_semiring :
    IsSetSemiring (image2 (· ×ˢ ·) {s : Set Ω | MeasurableSet s}
      {t : Set Ξ | MeasurableSet t}) where
  empty_mem := ⟨∅, MeasurableSet.empty, ∅, MeasurableSet.empty, by simp⟩
  inter_mem := by
    rintro _ ⟨s, hs, t, ht, rfl⟩ _ ⟨u, hu, v, hv, rfl⟩
    exact ⟨_, MeasurableSet.inter hs hu, _, MeasurableSet.inter ht hv, prod_inter_prod.symm⟩
  sdiff_eq_sUnion' := by
    rintro _ ⟨s, hs, t, ht, rfl⟩ _ ⟨u, hu, v, hv, rfl⟩
    let A := (s \ u) ×ˢ t
    let B := (s ∩ u) ×ˢ (t \ v)
    have hd : Disjoint A B := by
      rw [Set.disjoint_left]
      exact fun _ ha hb => ha.1.2 hb.1.2
    refine ⟨{A, B}, ?_, ?_, ?_⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, insert_subset_iff, singleton_subset_iff]
      exact ⟨⟨_, MeasurableSet.diff hs hu, _, ht, rfl⟩,
        ⟨_, MeasurableSet.inter hs hu, _, MeasurableSet.diff ht hv, rfl⟩⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton]
      intro x hx y hy hxy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hxy rfl).elim
      · exact (show y = B from hy).symm ▸ hd
      · exact (show x = B from hx).symm ▸ hd.symm
      · exact (hxy ((show x = B from hx).trans (show y = B from hy).symm)).elim
    · simp only [Finset.coe_insert, Finset.coe_singleton, sUnion_insert, sUnion_singleton]
      ext x
      simp only [A, B, mem_sdiff, mem_prod, mem_union, mem_inter_iff]
      tauto

theorem measure_le_of_rectangles {μ ν : Measure (Ω × Ξ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s t, MeasurableSet s → MeasurableSet t → μ (s ×ˢ t) ≤ ν (s ×ˢ t)) :
    μ ≤ ν := by
  let C := image2 (· ×ˢ ·) {s : Set Ω | MeasurableSet s} {t : Set Ξ | MeasurableSet t}
  have hu : univ ∈ C := ⟨univ, MeasurableSet.univ, univ, MeasurableSet.univ, univ_prod_univ⟩
  have hc : IsSetSemiring C := rectangles_semiring
  have hf (s : Set (Ω × Ξ)) (hs : s ∈ supClosure C) : μ s ≤ ν s := by
    obtain ⟨P, hp⟩ := hc.mem_supClosure_iff.mp hs
    have hm (b : Set (Ω × Ξ)) (hb : b ∈ P.parts) : MeasurableSet (id b) := by
      obtain ⟨a, ha, c, hc, rfl⟩ := hp hb
      exact MeasurableSet.prod ha hc
    have he : (⋃ b ∈ P.parts, id b) = s := by
      simpa only [Finset.sup_eq_iSup, iSup_eq_iUnion] using P.sup_parts
    calc
      μ s = ∑ b ∈ P.parts, μ (id b) := (congrArg μ he.symm).trans (measure_biUnion_finset P.disjoint hm)
      _ ≤ ∑ b ∈ P.parts, ν (id b) := by
        refine Finset.sum_le_sum fun b hb => ?_
        obtain ⟨a, ha, c, hc, rfl⟩ := hp hb
        exact h _ _ ha hc
      _ = ν s := (measure_biUnion_finset P.disjoint hm).symm.trans (congrArg ν he)
  refine Measure.le_iff.mpr fun s hs => ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨t, ht, he⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring
    (μ := μ + ν) hc ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr hu, by simp⟩
    generateFrom_prod.symm hs (ENNReal.coe_pos.mpr hε)
  have h₁ : μ s ≤ μ t + μ (t ∆ s) := by
    rw [symmDiff_comm]
    exact tsub_le_iff_left.mp le_measure_symmDiff
  have h₂ : ν t ≤ ν s + ν (t ∆ s) := tsub_le_iff_left.mp le_measure_symmDiff
  calc
    μ s ≤ ν s + ν (t ∆ s) + μ (t ∆ s) := h₁.trans (add_le_add_left ((hf t ht).trans h₂) _)
    _ = ν s + (μ + ν) (t ∆ s) := by rw [add_apply, add_assoc, add_comm (ν (t ∆ s))]
    _ ≤ ν s + ε := add_le_add_right he.le _

end UniqueCFT.Entropy.Kosaki
end
