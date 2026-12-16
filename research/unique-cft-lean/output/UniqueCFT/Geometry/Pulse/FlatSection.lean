module

public import UniqueCFT.Geometry.Pulse.FlatFrame
public import UniqueCFT.Geometry.Pulse.FlatFace

/-! A finite affine graph is covered by the spacelike developments
of its faces except for the intersections of distinct planes. The
intersections are cut off by a single compact support. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Flat

open Wedge Set

open Classical in
def ties (I : Finset Flat) : Finset (Flat × Flat) :=
  (I ×ˢ I).filter fun p => p.1 ≠ p.2

theorem mem_ties {I : Finset Flat} {a b : Flat} :
    (a,b) ∈ ties I ↔ (a ∈ I ∧ b ∈ I) ∧ a ≠ b := by
  simp only [ties, Finset.mem_filter, Finset.mem_product]

def seam (V : Set Point) (p : Flat × Flat) := p.1.graph ∩ p.2.graph ∩ closure V

namespace Pieces

variable {g : Slice} {I : Finset Flat} (h : Pieces I g.speed g.height)
    {V : Set Point}

include h in
theorem strict (a : ↥I) : ‖a.val.linear‖ < 1 :=
  (h.1 a.val a.property).trans_lt (show (g.speed : ℝ) < 1 from g.strict)

def face (V : Set Point) (a : ↥I) : Set Point :=
  patch g I a.val V (a.val.frame (h.strict a))

theorem face_open (ho : IsOpen V) (a : ↥I) : IsOpen (h.face V a) :=
  patch_open _ _ _ _ ho

theorem face_closure (a : ↥I) : closure (h.face V a) ⊆ closure V :=
  closure_mono inter_subset_right

theorem face_compact (hk : IsCompact (closure V)) (a : ↥I) :
    IsCompact (closure (h.face V a)) :=
  hk.of_isClosed_subset isClosed_closure (h.face_closure a)

theorem face_spacelike (a b : ↥I) (hab : a ≠ b) :
    ∀ p ∈ h.face V a, ∀ q ∈ h.face V b, spacelike p q :=
  fun _ hp _ hq => patch_spacelike h b.property (fun he => hab (Subtype.ext he))
    (a.val.frame_graph (h.strict a)) (b.val.frame_graph (h.strict b))
    (a.val.frame_spacelike (h.strict a)) (b.val.frame_spacelike (h.strict b)) hp hq

theorem cover {p : Point} (hp : p ∈ g.graph ∩ V)
    (hn : p ∉ ⋃ j ∈ ties I, seam V j) : p ∈ ⋃ a : ↥I, h.face V a := by
  obtain ⟨a, ha, he⟩ := h.2 (position p)
  have hp' : p ∈ a.graph := he.symm.trans hp.1
  let i : ↥I := ⟨a, ha⟩
  refine mem_iUnion.mpr ⟨i, region_mem_patch (a.frame_graph (h.strict i)) hp' ?_⟩
  refine ⟨hp.2, fun b hb hbe => ?_⟩
  by_contra hne
  exact hn (mem_iUnion₂.mpr ⟨(a,b), mem_ties.mpr ⟨⟨ha,hb⟩,Ne.symm hne⟩,
    ⟨⟨hp',hbe.symm.trans hp.1⟩,subset_closure hp.2⟩⟩)

end Pieces
end UniqueCFT.Geometry.Pulse.Flat
end
