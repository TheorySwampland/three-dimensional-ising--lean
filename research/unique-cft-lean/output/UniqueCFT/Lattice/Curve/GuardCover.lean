module

public import UniqueCFT.Lattice.Loop.ContactRegion
public import UniqueCFT.Lattice.Curve.Regular
import UniqueCFT.Lattice.Planar.SeamLimit
import Mathlib.Tactic.Linarith

/-! The cut identities are unchanged if the two guards are chosen
from a coordinated family of neighborhoods. The covering regions need
not be open, and may be selected after all the angular apertures. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.LineCut

open Set Metric Narrow Bornology

def gateWith (p : LineCut) (C : Bool → Set ℂ) : Gate :=
  { p.gate with guard := fun i => C i \ p.unionWing }

structure Protect (p : LineCut) (C : Bool → Set ℂ) : Prop where
  inner : ∀ i, thickening p.δ (p.cut i) ⊆ C i
  outer : ∀ i, C i ⊆ thickening (2*p.δ) (p.cut i)
  curve : ∀ i, CurveCover (frontier (C i))
  bounded : ∀ i, IsBounded (C i)

variable {p : LineCut} {C : Bool → Set ℂ} {z : ℂ} {i : Bool}

theorem Protect.side (hc : p.Protect C) (hz : z ∈ C i) : p.ρ+p.δ ≤ p.coord i z := by
  obtain ⟨w,hw,hd⟩ := mem_thickening_iff.mp (hc.outer i hz)
  have he := p.coord_le i w z
  rw [dist_comm] at he
  linarith only [he,hd,hw.2,p.small,p.positive]

theorem Protect.disjoint (hc : p.Protect C) : Disjoint (C false) (C true) := by
  apply disjoint_left.mpr
  intro z hz hw
  have he : p.coord true z = -p.coord false z := p.coord_not false z
  linarith only [he,hc.side hz,hc.side hw,p.pos,p.positive]

variable (h : p.Valid)
include h

theorem Valid.guard_freeWith (hc : p.Protect C) (i : Bool) :
    (p.gateWith C).separated ((p.gateWith C).guard i) (p.wing (!i) ∪ p.joint) := by
  left
  intro z hz _
  obtain ⟨v,hv,hd⟩ := mem_thickening_iff.mp (hc.outer i hz.1)
  refine ⟨?_,fun w hw _ => ?_⟩
  · change ‖z‖ ≤ p.R
    have ht := dist_triangle z v 0
    rw [dist_zero_right,dist_zero_right] at ht
    linarith only [ht,hd,h.bound _ hv.1.1.1]
  change p.δ ≤ dist z w
  linarith only [p.coord_le i z w,hc.side (i := i) hz.1,h.small_coord hw]

theorem Valid.cut_freeWith (hc : p.Protect C) (i : Bool) :
    (p.gateWith C).separated (p.cut i) ((p.gateWith C).guard i ∪ p.wing i)ᶜ := by
  left
  intro z hz _
  refine ⟨h.support_le hz.1.1.1,?_⟩
  intro w hw _
  change p.δ ≤ dist z w
  by_contra! hd
  have ht := hc.inner i (mem_thickening_iff.mpr ⟨z,hz,(dist_comm w z).trans_lt hd⟩)
  have hv : w ∈ p.unionWing := by_contra fun hn => hw (.inl ⟨ht,hn⟩)
  have hs : w ∈ p.wing (!i) ∪ p.joint := by
    have hx : w ∉ p.wing i := fun hx => hw (.inr hx)
    rcases hv with hl|hl
    · cases i
      · exact .inl (hl.resolve_left hx)
      exact .inl (hl.resolve_right hx)
    exact .inr hl
  linarith only [h.small_coord hs,p.coord_le i z w,hz.2,hd,p.small,p.positive]

theorem Valid.cutsWith (hc : p.Protect C) : (p.gateWith C).Cuts ∅ :=
  ⟨p.wings,h.cuts.central,fun _ _ hz => hz.2,
    hc.disjoint.mono sdiff_subset sdiff_subset,h.cuts.cut_inside,h.cuts.keep_inside,
    h.guard_freeWith hc,h.cut_freeWith hc,h.far_free,.inl (fun _ hz => hz.elim),
    disjoint_bot_left,fun i => union_subset (h.retained i)
      (sdiff_subset.trans ((hc.outer i).trans (h.buffer i))),h.ends,h.groups⟩

theorem Valid.opensWith (C : Bool → Set ℂ) :
    (p.gateWith C).Opens ∅ p.B p.U p.V :=
  ⟨h.opens.prior,h.left,h.right,h.hole,h.opens.deep,h.opens.inlet,h.opens.outlet,
    h.opens.middle,h.opens.remainder⟩

omit h in
private theorem join_cover {A B : Set ℂ} (ha : CurveCover (frontier A))
    (hb : CurveCover (frontier B)) : CurveCover (frontier (A ∪ B)) :=
  (ha.union hb).mono ((frontier_union_subset _ _).trans
    (union_subset_union inter_subset_left inter_subset_right))

omit h in
theorem Valid.regionsWith (_hv : p.Valid) (hc : p.Protect C) (hg : p.gate.Regions) :
    (p.gateWith C).Regions := by
  have hj : CurveCover (frontier p.gate.joint) := by
    apply (Gate.curve_collect fun k hk => (hg.base k hk).1).mono
    simpa only [Gate.joint,collect,Finset.mem_range,Finset.mem_coe] using
      (Finset.range p.gate.count).finite_toSet.frontier_biUnion_subset p.gate.base
  have hu := join_cover (join_cover (hg.wing false) (hg.wing true)) hj
  exact ⟨hg.base,hg.piece,hg.hole,hg.wing,hg.keep,
    fun i => ⟨(hc.curve i).frontier_diff hu,(hc.bounded i).subset sdiff_subset⟩,hg.cut⟩

end UniqueCFT.Entropy.Sweep.Curve.LineCut
end
