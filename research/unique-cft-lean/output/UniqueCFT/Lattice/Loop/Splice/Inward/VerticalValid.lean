module

public import UniqueCFT.Lattice.Loop.Splice.Inward.VerticalRetain
public import UniqueCFT.Lattice.Loop.Splice.Inward.VerticalGroup
import Mathlib.Tactic.Linarith

/-! The exterior admits a second cut with two disk stations. The
transverse levels may move without changing the active sets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical

open Anchor Set Metric Curve

variable {p : Track} {B U V : Set ℂ} (h : Vertical p B U V) {q : ℝ}

theorem valid (hq : 0 < q) (hl : p.ρ/4096 ≤ q) (hs : q ≤ p.ρ/1024) :
    (h.line q hq).Valid := by
  refine ⟨h.bounded hq hl hs,h.inlet,h.outlet,?_,?_,?_,h.deep hq hl hs,?_,?_,
    fun _ hz => h.on_axis hq hl hs hz,?_,?_,h.ends hq hl hs,h.groups hq hl hs⟩
  · exact disjoint_left.mpr fun _ hz hw => hw (subset_closure (Or.inl (Or.inl hz)))
  · exact disjoint_left.mpr fun _ hz hw => hw (subset_closure (Or.inr hz))
  · exact compl_subset_compl.mpr (h.whole_room hl hs)
  · rw [h.joint_eq hq]
    intro z hz
    exact ⟨hz.elim (fun ha => h.pad_free hs ha) (fun ha => h.pad_free hs ha),
      fun hh => hh (Or.inr hz)⟩
  · rw [h.joint_eq hq]
    exact fun _ hz => hz.elim (fun h => (pad_strip h).1.le) (fun h => (pad_strip h).1.le)
  · intro i z hz
    exact h.retained hq hl hs hz.1 ((show (h.line q hq).coord i z ≤ 3*q/2 from hz.2).trans
      (by linarith only [hq]))
  intro i z hz
  obtain ⟨w,hw,hd⟩ := mem_thickening_iff.mp hz
  exact h.buffer hq hl hs hw.1.1 hw.2
    ((show (h.line q hq).coord i w ≤ 3*q/2 from hw.1.2).trans (by linarith only [hq])) hd

theorem flex_valid (hq : 0 < q) (hl : p.ρ/4096 ≤ q) (hs : q ≤ p.ρ/1024)
    {a b : ℝ} (H : (h.line q hq).Bend a b) : ((h.line q hq).flex H).Valid := by
  apply (h.valid hq hl hs).flex
  · intro i
    rw [LineCut.flex_keep]
    exact fun _ hz => h.retained hq hl hs hz.1 (hz.2.trans H.high)
  intro i
  rw [LineCut.flex_cut]
  intro z hz
  obtain ⟨w,hw,hd⟩ := mem_thickening_iff.mp hz
  exact h.buffer hq hl hs hw.1 (H.low.trans hw.2.1) (hw.2.2.trans H.high) hd

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical
end
