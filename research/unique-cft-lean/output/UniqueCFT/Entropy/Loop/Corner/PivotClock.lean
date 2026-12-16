module

public import UniqueCFT.Entropy.Loop.Corner.PivotCost
public import UniqueCFT.Entropy.Loop.Corner.PivotMotion
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! The height at each horizontal position between the anchors is
strictly increasing in the angle. This selects a common measurable
time of entry for all sites swept through the finite window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot

open Real Set MeasureTheory TwoSided

variable {s T x β M : ℝ} {z : ℂ} {S : Finset Site → ℝ}

theorem time_spec (hs : 0 ≤ s) (ht : 4*s < T) (hz : z ∈ swept s T) :
    time s T z ∈ Ico 0 (π/2) ∧ pivotHeight s T (time s T z) z.re = z.im := by
  have hx : |z.re| < T := sub_pos.mp hz.1
  have hm := strictMonoOn_pivotHeight hs (by linarith only [ht,hs] : s < T) hx
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc pi_div_two_pos.le
    (continuousOn_pivotHeight hs T z.re) (show z.im ∈ Icc (pivotHeight s T 0 z.re)
      (pivotHeight s T (π/2) z.re) from ⟨hz.2.1,hz.2.2.le⟩)
  have hb' : b < π/2 := lt_of_le_of_ne hb.2 fun hh =>
    hz.2.2.ne (he.symm.trans (congrArg (fun t => pivotHeight s T t z.re) hh))
  have hu : {a ∈ Icc (0:ℝ) (π/2) | pivotHeight s T a z.re = z.im} = {b} := by
    ext a
    exact ⟨fun ha => hm.injOn ha.1 hb (ha.2.trans he.symm),fun ha =>
      (mem_singleton_iff.mp ha).symm ▸ (show b ∈ {t ∈ Icc (0:ℝ) (π/2) |
        pivotHeight s T t z.re = z.im} from ⟨hb,he⟩)⟩
  rw [time,ite_eq_left hz,hu,csSup_singleton]
  exact ⟨⟨hb.1,hb'⟩,he⟩

theorem time_mem (hs : 0 ≤ s) (ht : 4*s < T) (z : ℂ) : time s T z ∈ Ico 0 (π/2) := by
  by_cases hz : z ∈ swept s T
  · exact (time_spec hs ht hz).1
  rw [time,ite_eq_right hz]
  exact ⟨le_rfl,pi_div_two_pos⟩

theorem time_lt (hs : 0 ≤ s) (ht : 4*s < T) (hz : z ∈ swept s T)
    (hb : β ∈ Icc 0 (π/2)) :
    time s T z < β ↔ z.im < pivotHeight s T β z.re := by
  obtain ⟨hu,he⟩ := time_spec hs ht hz
  have hm := strictMonoOn_pivotHeight hs (by linarith only [ht,hs] : s < T) (sub_pos.mp hz.1)
  exact (hm.lt_iff_lt (Ico_subset_Icc_self hu) hb).symm.trans
    (by rw [he])

theorem curve_mem (hs : 0 ≤ s) (ht : 4*s < T) (hx : |x| < T)
    (hb : β ∈ Ico 0 (π/2)) :
    Complex.mk x (pivotHeight s T β x) ∈ swept s T := by
  have hm := strictMonoOn_pivotHeight hs (by linarith only [ht,hs] : s < T) hx
  have hb' := Ico_subset_Icc_self hb
  exact ⟨sub_pos.mpr hx,hm.monotoneOn (left_mem_Icc.mpr pi_div_two_pos.le) hb' hb.1,
    hm hb' (right_mem_Icc.mpr pi_div_two_pos.le) hb.2⟩

theorem time_eq (hs : 0 ≤ s) (ht : 4*s < T) (hx : |x| < T)
    (hb : β ∈ Ico 0 (π/2)) :
    time s T (Complex.mk x (pivotHeight s T β x)) = β := by
  obtain ⟨ha,he⟩ := time_spec hs ht (curve_mem hs ht hx hb)
  exact (strictMonoOn_pivotHeight hs (by linarith only [ht,hs] : s < T) hx).injOn
    (Ico_subset_Icc_self ha) (Ico_subset_Icc_self hb) he

theorem cost_eq (S : Finset Site → ℝ) (hs : 0 ≤ s) (ht : 4*s < T) (hx : |x| < T)
    (hb : β ∈ Ico 0 (π/2)) :
    cost S s T (Complex.mk x (pivotHeight s T β x)) =
      defect S s T β (Complex.mk x (pivotHeight s T β x)) := by
  rw [cost,time_eq hs ht hx hb]

theorem measurable_swept (s T : ℝ) : MeasurableSet (swept s T) :=
  (measurableSet_lt measurable_const ((measurable_room T).comp Complex.measurable_re)).inter
    ((measurableSet_le ((measurable_pivotHeight s T 0).comp Complex.measurable_re)
      Complex.measurable_im).inter (measurableSet_lt Complex.measurable_im
        ((measurable_pivotHeight s T (π/2)).comp Complex.measurable_re)))

theorem measurable_time (hs : 0 ≤ s) (ht : 4*s < T) : Measurable (time s T) := by
  apply measurable_of_Iio
  intro b
  rcases le_or_gt b 0 with hb|hb
  · rw [show time s T ⁻¹' Iio b = ∅ from eq_empty_of_forall_notMem fun z hz =>
      (not_lt.mpr (hb.trans (time_mem hs ht z).1)) hz]
    exact MeasurableSet.empty
  rcases lt_or_ge (π/2) b with hu | hu
  · rw [show time s T ⁻¹' Iio b = univ from eq_univ_of_forall fun z =>
      ((time_mem hs ht z).2.trans hu)]
    exact MeasurableSet.univ
  have he : time s T ⁻¹' Iio b = (swept s T)ᶜ ∪ below s T b := by
    ext z
    by_cases hz : z ∈ swept s T
    · simp only [mem_preimage,mem_Iio,time_lt hs ht hz ⟨hb.le,hu⟩,mem_union,mem_compl_iff,
        hz,not_true_eq_false,false_or]
      rfl
    simp only [mem_preimage,mem_Iio,time,ite_false,hb,mem_union,mem_compl_iff,
      not_false_eq_true,hz,true_or]
  rw [he]
  exact (measurable_swept _ _).compl.union (measurable_below _ _ _)

theorem measurable_cost (S : Finset Site → ℝ) (hs : 0 ≤ s) (ht : 4*s < T) :
    Measurable (cost S s T) :=
  measurable_defect S s T (measurable_time hs ht) measurable_id'

end UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot
end
