module

public import UniqueCFT.Entropy.Loop.Corner.PivotClock
public import UniqueCFT.Entropy.Loop.Corner.PivotFit
public import UniqueCFT.Entropy.Loop.Corner.PivotTie
public import UniqueCFT.Entropy.Loop.Corner.PivotAverage
import Mathlib.Tactic.Linarith

/-! The finite sweep includes its initial lower history in the actual
unbounded corner. Its reverse history lies in the complementary corner.
This bounds the whole pressure discrepancy by the finite sample gain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot

open Real Set MeasureTheory TwoSided

variable {s T x β M : ℝ} {z w : ℂ} {S : Finset Site → ℝ}

theorem endpoints_fit (hs : 0 ≤ s) (ht : 4*s < T) :
    Fits T (pivotHeight s T 0) (pivotHeight s T (π/2)) :=
  pivot_fits hs (by linarith only [hs,ht] : s < T)
    (left_mem_Icc.mpr pi_div_two_pos.le) (right_mem_Icc.mpr pi_div_two_pos.le)

theorem window_swept (hs : 0 ≤ s) (ht : 4*s < T) :
    Window (swept s T) :=
  (endpoints_fit hs ht).window_added (measurable_pivotHeight _ _ _) (measurable_pivotHeight _ _ _)

theorem integrable_cost (h : StripEntropy S M) (hs : 0 ≤ s) (ht : 4*s < T) :
    IntegrableOn (cost S s T) (swept s T) := by
  have : IsFiniteMeasure (volume.restrict (swept s T)) :=
    isFiniteMeasure_restrict.mpr (window_swept hs ht).bounded.measure_lt_top.ne
  exact Integrable.of_bound (measurable_cost S hs ht).aestronglyMeasurable (2*M)
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact cost_bound h.site s T z)

theorem time_untied (hs : 0 ≤ s) (ht : 4*s < T) :
    Untied (swept s T) (time s T) := by
  filter_upwards [ae_restrict_mem (measurable_swept s T)] with z hz
  obtain ⟨hb,he⟩ := time_spec hs ht hz
  filter_upwards [edge_untied hs (Ico_subset_Icc_self hb) T z he.symm] with a ha i hi hw hh
  exact ha i hi (by rw [← hh]; exact (time_spec hs ht hw).2.symm)

theorem lower_history (hs : 0 ≤ s) (ht : 4*s < T) (hb : β ∈ Icc 0 (π/2))
    (hw : w ∈ roof T (pivotHeight s T (π/2)) \ swept s T) :
    w ∈ below s T β := by
  have hT : s < T := by linarith only [hs,ht]
  rcases lt_or_ge |w.re| T with hx|hx
  · have hu : w.im < pivotHeight s T 0 w.re :=
      lt_of_not_ge fun h => hw.2 ⟨sub_pos.mpr hx,h,hw.1.2⟩
    exact hu.trans_le ((strictMonoOn_pivotHeight hs hT hx).monotoneOn
      (left_mem_Icc.mpr pi_div_two_pos.le) hb hb.1)
  exact hw.1.2.trans_le (antitoneOn_pivotHeight hs hT hx hb
    (right_mem_Icc.mpr pi_div_two_pos.le) hb.2)

theorem upper_history (hs : 0 ≤ s) (ht : 4*s < T) (hb : β ∈ Icc 0 (π/2))
    (hw : w ∈ buffer T (pivotHeight s T 0) (pivotHeight s T (π/2)) \
      roof T (pivotHeight s T (π/2))) : w ∉ below s T β := by
  have hT : s < T := by linarith only [hs,ht]
  have hu : pivotHeight s T (π/2) w.re ≤ w.im :=
    le_of_not_gt fun h => hw.2 ⟨hw.1.1,h⟩
  rcases lt_or_ge |w.re| T with hx|hx
  · exact not_lt.mpr (((strictMonoOn_pivotHeight hs hT hx).monotoneOn hb
      (right_mem_Icc.mpr pi_div_two_pos.le) hb.2).trans hu)
  exact not_lt.mpr ((antitoneOn_pivotHeight hs hT hx
    (left_mem_Icc.mpr pi_div_two_pos.le) hb hb.1).trans (hw.1.2 (sub_nonpos.mpr hx) hu))

theorem history_bracket (hs : 0 ≤ s) (ht : 4*s < T) (z : ℂ) :
    Panel.Sandwiched (swept s T) (roof T (pivotHeight s T (π/2)))
      (buffer T (pivotHeight s T 0) (pivotHeight s T (π/2))) (time s T) z
      (below s T (time s T z)) (below s T (time s T z)) := by
  have hb := Ico_subset_Icc_self (time_mem hs ht z)
  constructor
  · rintro w (hw|⟨hw,hh⟩)
    · exact lower_history hs ht hb hw
    exact (time_lt hs ht hw hb).mp hh
  rintro w (hw|⟨hw,hh⟩)
  · exact upper_history hs ht hb hw
  exact fun hi => (neg_lt_neg_iff.mp hh).asymm ((time_lt hs ht hw hb).mpr hi)

theorem integral_cost (h : StripEntropy S M) (he : ExteriorDecay S)
    (hs : 0 ≤ s) (ht : 4*s < T) :
    (∫ z in swept s T, cost S s T z) ≤
      ∫ ω, sample S T (pivotHeight s T 0) (pivotHeight s T (π/2)) ω ∂law := by
  have hf := endpoints_fit hs ht
  have hb := measurable_pivotHeight s T 0
  have hu := measurable_pivotHeight s T (π/2)
  have g := hf.frame hb hu
  have hm := measurable_time hs ht
  rw [integral_sample hf hb hu,← g.integral_pair h.submod h.translate h.site hm (time_untied hs ht)]
  apply integral_mono (integrable_cost h hs ht) (g.integrable_pair h.site hm)
  intro z
  let A := below s T (time s T z)
  have ha : MeasurableSet A := measurable_below _ _ _
  have h₁ := window_history g.active (g.region.sdiff g.active) hm z
  have h₂ := window_history g.active (g.outer.sdiff g.region) hm.neg z
  have hh := history_bracket hs ht z
  rw [cost,defect,pressure_inside h.site ha,Panel.pair,
    ← inside_finite h.submod h.site h₁,← inside_finite h.submod h.site h₂]
  linarith only [inside_antitone h.submod h.site h₁.measurable ha hh.1 z,
    inside_antitone h.submod h.site h₂.measurable ha.compl hh.2 z,
    inside_opposite h.submod h.site he ha z]

end UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot
end
