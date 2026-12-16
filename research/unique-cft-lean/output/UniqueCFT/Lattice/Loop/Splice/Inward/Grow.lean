module

public import UniqueCFT.Lattice.Loop.Splice.Inward.RiseCross
public import UniqueCFT.Lattice.Loop.Splice.Inward.RiseCore
public import UniqueCFT.Lattice.Loop.Splice.Inward.Lift
public import UniqueCFT.Lattice.Loop.Splice.Inward.Valid
public import UniqueCFT.Lattice.Loop.Splice.Inward.Region
public import UniqueCFT.Lattice.Loop.Splice.Inward.Tight
public import UniqueCFT.Lattice.Loop.ContactPortionOpen

/-! Strict growth for every simultaneous state of the inward cut.
The center of dilation stays in the missing cap. The motion of the
two thresholds and the two terminal groups is synchronized. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Set Metric Anchor Curve LineCut
open Geometry.Collar.Band (levels lowCut highCut)

variable {a x y k : ℝ} {z : ℂ} {s : State}

private theorem support_inner (p : Track)
    (hz : z ∈ interior (closure (p.center ∪ p.addition false ∪ p.addition true)))
    (hn : p.r-p.ρ < dist z (pole p.r)) : z ∈ interior (closure p.plan.support) := by
  let E := p.center ∪ p.addition false ∪ p.addition true
  have hs : E ⊆ p.plan.support ∪ closedBall (pole p.r) (p.r-p.ρ) := by
    rintro w ((hw|hw)|hw)
    · by_cases he : w ∈ closedBall (pole p.r) (p.r-p.ρ)
      · exact Or.inr he
      exact Or.inl (Or.inr ⟨hw,fun h => he h.1⟩)
    · exact Or.inl (Or.inl (Or.inl hw))
    exact Or.inl (Or.inl (Or.inr hw))
  have hc := closure_mono hs
  rw [closure_union (s := p.plan.support),isClosed_closedBall.closure_eq] at hc
  have ho := isOpen_interior (s := closure E) |>.sdiff
    (isClosed_closedBall (x := pole p.r) (ε := p.r-p.ρ))
  exact ho.subset_interior_iff.mpr (fun _ h => (hc (interior_subset h.1)).resolve_right h.2)
    ⟨hz,hn.not_ge⟩

private theorem state_source (p : Track) (H : p.plan.Bend (lowCut x) (highCut a x))
    (hz : z ∈ closure (s.area (p.plan.flex H).gate.inner)) :
    (s.joint = true ∧ z ∈ closure p.plan.joint) ∨
    ∃ i, z ∈ closure (p.plan.wing i) ∧
      (s.part i).broad (lowCut x) (highCut a x) (orient i (p.axisCut z)) := by
  have he (i : Bool) (hi : z ∈ closure ((s.part i).area (p.plan.flex H).gate.inner i)) :
      z ∈ closure (p.plan.wing i) ∧
      (s.part i).broad (lowCut x) (highCut a x) (orient i (p.axisCut z)) :=
    ⟨closure_mono (fun _ h => interior_subset (H.broad h).1) hi,(H.area_upper hi).2⟩
  rw [State.area,closure_union,closure_union] at hz
  rcases hz with (hz|hz)|hz
  · split at hz
    · next hj =>
      exact Or.inl ⟨hj,closure_mono (p.plan.flex H).gate.inner_joint_subset hz⟩
    simp at hz
  · exact Or.inr ⟨false,he false hz⟩
  exact Or.inr ⟨true,he true hz⟩

namespace Rise

variable {p : Track} (h : Rise p x y k)
include h

private theorem from_joint (hz : z ∈ closure h.start.plan.joint) :
    lift p.r p.b k z ∈ interior (closure h.finish.plan.joint) := by
  rw [h.start.joint_eq,closure_union] at hz
  rcases hz with hz|hz
  · have hi : h.start.core ⊆ h.start.center ∪ h.start.addition false ∪ h.start.addition true :=
      fun _ hw => Or.inl (Or.inl hw.1)
    have hu := h.start.lift_support h.step h.long z (closure_mono hi hz)
    rw [h.finish.joint_eq]
    exact interior_mono (closure_mono subset_union_left) (h.core_grow hz hu)
  apply h.finish.joint_open.subset_interior_iff.mpr subset_closure
  rw [h.finish.joint_eq]
  exact Or.inr (h.pad_grow hz)

private theorem from_wing {i : Bool} (hz : z ∈ closure (h.start.plan.wing i)) :
    lift p.r p.b k z ∈ interior (closure h.finish.plan.support) := by
  have hi : h.start.plan.wing i ⊆ h.start.center ∪ h.start.addition false ∪ h.start.addition true := by
    rintro w ⟨((hw|hw)|hw),_⟩
    · exact Or.inl (Or.inr hw)
    · exact Or.inr hw
    exact Or.inl (Or.inl hw.1)
  exact h.finish.support_inner (h.start.lift_support h.step h.long z (closure_mono hi hz))
    (h.floor (h.wing_floor hz))

theorem grow (ha : 0 < a) (hx : x ∈ levels a) (hy : y ∈ levels a)
    (H : h.start.plan.Bend (lowCut x) (highCut a x))
    (H' : h.finish.plan.Bend (lowCut y) (highCut a y))
    (hs : s.Fits) (hz : z ∈ closure (s.area (h.start.plan.flex H).gate.inner)) :
    lift p.r p.b k z ∈ interior (closure (s.area (h.finish.plan.flex H').gate.inner)) := by
  have hv := h.finish.flex_valid H'
  have hr := h.finish.flex_regions H' hv
  rcases h.start.state_source H hz with ⟨hj,hi⟩|⟨i,hi,hb⟩
  · exact State.interior_central H' hr hj (h.from_joint hi)
  rcases lt_or_ge 0 (orient i (p.axisCut (lift p.r p.b k z))) with hp|hp
  · exact State.interior_closure hs H' hv hr (h.from_wing hi)
      (p.strict_level ha hx hy h.lt h.upper h.ratio hb hp)
  obtain ⟨hj,ht⟩ := h.cross ha hx hy hs hi hb hp
  exact State.interior_central H' hr hj
    (h.finish.joint_open.subset_interior_iff.mpr subset_closure ht)

end Rise

variable (p : Track)

theorem grow (ha : 0 < a) (hx : x ∈ levels a) (hy : y ∈ levels a)
    (hlt : x < y) (hu : y ≤ p.ρ) (hk : k = (p.r-x/256)/(p.r-y/256))
    (H : (p.adjust x (ha.trans_le hx.1) (hlt.le.trans hu)).plan.Bend (lowCut x) (highCut a x))
    (H' : (p.adjust y (ha.trans_le hy.1) hu).plan.Bend (lowCut y) (highCut a y))
    (hs : s.Fits)
    (hz : z ∈ closure (s.area
      ((p.adjust x (ha.trans_le hx.1) (hlt.le.trans hu)).plan.flex H).gate.inner)) :
    lift p.r p.b k z ∈ interior (closure (s.area
      ((p.adjust y (ha.trans_le hy.1) hu).plan.flex H').gate.inner)) :=
  (show Rise p x y k from ⟨ha.trans_le hx.1,hlt,hu,hk⟩).grow ha hx hy H H' hs hz

theorem tight_grow (ha : 0 < a) (hx : x ∈ levels a) (hy : y ∈ levels a)
    (hlt : x < y) (hu : y ≤ p.ρ) (hk : k = (p.r-x/256)/(p.r-y/256))
    (H : (p.adjust x (ha.trans_le hx.1) (hlt.le.trans hu)).tightPlan.Bend (lowCut x) (highCut a x))
    (H' : (p.adjust y (ha.trans_le hy.1) hu).tightPlan.Bend (lowCut y) (highCut a y))
    (hs : s.Fits)
    (hz : z ∈ closure (s.area
      ((p.adjust x (ha.trans_le hx.1) (hlt.le.trans hu)).tightPlan.flex H).gate.inner)) :
    lift p.r p.b k z ∈ interior (closure (s.area
      ((p.adjust y (ha.trans_le hy.1) hu).tightPlan.flex H').gate.inner)) :=
  p.grow ha hx hy hlt hu hk ⟨H.low,H.gap,H.high⟩ ⟨H'.low,H'.gap,H'.high⟩ hs hz

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
