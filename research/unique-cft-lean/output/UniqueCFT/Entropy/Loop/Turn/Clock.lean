module

public import UniqueCFT.Entropy.Loop.Turn.Boundary
public import UniqueCFT.Entropy.Loop.Turn.Tie
import Mathlib.Topology.Order.IntermediateValue

/-! During the double-pivot rotation every active point is crossed
exactly once. The pressure sweep follows the reverse order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Turn

open Set MeasureTheory Filter TwoSided

structure Passage (R δ : ℝ) : Prop extends Range R δ where
  continuous : ∀ x ∈ Ioo 0 (64*R), ContinuousOn (fun t => roof R t x) (Icc 0 δ)
  strict : ∀ x ∈ Ioo 0 (64*R), StrictMonoOn (fun t => roof R t x) (Icc 0 δ)

variable {R δ t x : ℝ} {z : ℂ}

namespace Passage

variable (h : Passage R δ)

include h in
theorem meet (hz : z ∈ shell R δ) :
    ∃ t ∈ Ioo 0 δ, roof R t (-z.re) = -z.im := by
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc h.width.le (h.continuous _ hz.1)
    (Ioo_subset_Icc_self hz.2)
  refine ⟨t,⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩,he⟩
  · rintro rfl
    exact hz.2.1.ne he
  rintro rfl
  exact hz.2.2.ne he.symm

open Classical in
def visit (z : ℂ) : ℝ :=
  if hz : z ∈ shell R δ then (h.meet hz).choose else 0

def clock (z : ℂ) := -(h.visit z)

theorem at_visit (hz : z ∈ shell R δ) :
    h.visit z ∈ Ioo 0 δ ∧ roof R (h.visit z) (-z.re) = -z.im := by
  rw [visit,dite_eq_left hz]
  exact (h.meet hz).choose_spec

theorem at_clock (z : ℂ) (hz : z ∈ shell R δ) :
    -h.clock z ∈ Ioo 0 δ ∧ roof R (-h.clock z) (-z.re) = -z.im := by
  rw [clock,neg_neg]
  exact h.at_visit hz

theorem at_front (ht : t ∈ Ioo 0 δ) (hx : x ∈ Ioo 0 (64*R)) :
    mark x (roof R t x) ∈ shell R δ ∧ h.clock (mark x (roof R t x)) = -t := by
  have ht' := Ioo_subset_Icc_self ht
  have hz : mark x (roof R t x) ∈ shell R δ := by
    simp only [shell,mem_ofPred,mark,neg_neg]
    exact ⟨hx,h.strict _ hx (left_mem_Icc.mpr h.width.le) ht' ht.1,
      h.strict _ hx ht' (right_mem_Icc.mpr h.width.le) ht.2⟩
  obtain ⟨hu,he⟩ := h.at_visit hz
  refine ⟨hz,congrArg Neg.neg ((h.strict _ hx).injOn (Ioo_subset_Icc_self hu) ht' ?_)⟩
  simpa only [mark,neg_neg] using he

theorem visit_range (z : ℂ) : h.visit z ∈ Icc 0 δ := by
  by_cases hz : z ∈ shell R δ
  · exact Ioo_subset_Icc_self (h.at_visit hz).1
  rw [visit,dite_eq_right hz]
  exact left_mem_Icc.mpr h.width.le

theorem measurable_clock : Measurable h.clock := by
  apply Measurable.neg
  apply measurable_of_Iio
  intro t
  rcases le_or_gt t 0 with ht|ht
  · rw [show h.visit ⁻¹' Iio t = ∅ from eq_empty_of_forall_notMem fun z hz =>
      (not_lt.mpr (ht.trans (h.visit_range z).1)) hz]
    exact MeasurableSet.empty
  rcases lt_or_ge δ t with hu|hu
  · rw [show h.visit ⁻¹' Iio t = univ from eq_univ_of_forall fun z =>
      ((h.visit_range z).2.trans_lt hu)]
    exact MeasurableSet.univ
  have he : h.visit ⁻¹' Iio t = (shell R δ)ᶜ ∪ {z : ℂ | down z < roof R t (along z)} := by
    ext z
    by_cases hz : z ∈ shell R δ
    · simp only [mem_preimage,mem_Iio,mem_union,mem_compl_iff,hz,not_true_eq_false,false_or,
        mem_ofPred,down,along]
      rw [←(h.at_visit hz).2]
      exact ((h.strict _ hz.1).lt_iff_lt (h.visit_range z) ⟨ht.le,hu⟩).symm
    rw [mem_preimage,mem_Iio,visit,dite_eq_right hz]
    exact iff_of_true ht (Or.inl hz)
  rw [he]
  exact h.shell_window.measurable.compl.union
    (measurableSet_lt down_measurable ((roof_section _ _).comp along_measurable))

theorem untied_clock : Untied (shell R δ) h.clock := by
  filter_upwards [ae_restrict_mem h.shell_window.measurable] with z hz
  obtain ⟨ht,he⟩ := h.at_visit hz
  filter_upwards [(h.angle (Ioo_subset_Icc_self ht)).untied z hz.1.1 he.symm]
    with v hv i hi hw hm
  have hu : h.visit (z + rotation v (embed i)) = h.visit z := neg_injective hm
  apply hv i hi hw.1.1
  rw [←hu]
  exact (h.at_visit hw).2.symm

end Passage
end UniqueCFT.Entropy.Sweep.Shoulder.Turn
end
