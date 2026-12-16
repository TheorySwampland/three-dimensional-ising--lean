module

public import UniqueCFT.Model.Loop.Admit
public import UniqueCFT.Lattice.Curve.Addition
public import UniqueCFT.Lattice.Curve.OuterReading

/-! The near and distant parts recover an unmeasured wing up to
the frontier of the retained piece. A distant piece is separated
from the entire opposite wing even after the latter is restored. -/

@[expose] public section
namespace UniqueCFT.Entropy.Sweep.Curve.Gate

open Set Narrow

variable {g : Gate} {P U V : Set ℂ}

theorem separated.shrink {A B X Y : Set ℂ} (h : g.separated A B)
    (hx : X ⊆ A) (hy : Y ⊆ B) : g.separated X Y := by
  rcases h with h|h
  · exact .inl fun x h' hs => ⟨(h x (hx h') hs).1,
      fun y hy' => (h x (hx h') hs).2 y (hy hy')⟩
  exact .inr fun y h' hs => ⟨(h y (hy h') hs).1,
    fun x hx' => (h y (hy h') hs).2 x (hx hx')⟩

namespace Cuts

variable (h : g.Cuts P)

include h

theorem near_rest (i : Bool) : g.near i ⊆ g.rest i :=
  sdiff_subset_sdiff_left (h.keep_inside _)

theorem far_rest (i : Bool) : g.far i ⊆ g.rest i :=
  sdiff_subset_sdiff_right (closure_mono (h.cut_inside _))

theorem other_rest (i : Bool) : g.farOther i ⊆ g.rest (!i) := by
  cases i
  · exact h.near_rest true
  exact Subset.rfl

theorem far_split (i : Bool) (hk : CurveCover (frontier (g.keep i))) :
    OffSeam (g.near i ∪ g.far i) (g.rest i) := by
  refine ⟨_,hk,fun z hz => ⟨fun hz' => union_subset (h.near_rest i) (h.far_rest i) hz',?_⟩⟩
  intro hr
  by_cases he : z ∈ closure (g.keep i)
  · exact .inl ⟨interior_subset (by_contra fun h => hz ⟨he,h⟩),hr.2⟩
  exact .inr ⟨hr.1,he⟩

theorem far_apart (i : Bool) : g.separated (g.far i) (g.joint ∪ g.near i ∪ g.farOther i) := by
  refine (h.far_free i).shrink (sdiff_subset_sdiff_right subset_closure)
    (union_subset (union_subset subset_union_right ?_) ?_)
  · exact (sdiff_subset_sdiff_right subset_closure).trans
      (subset_union_left.trans subset_union_left)
  exact ((h.other_rest i).trans sdiff_subset).trans (subset_union_right.trans subset_union_left)

theorem marks_untouched (i : Bool) :
    Disjoint g.marks (g.joint ∪ g.rest i ∪ g.rest (!i)) := by
  have hw (j : Bool) := (h.cut_inside j).trans (h.keep_inside j)
  have hd (j : Bool) : Disjoint (g.guard j) (g.joint ∪ g.rest false ∪ g.rest true) := by
    apply disjoint_left.mpr
    rintro z hz ((h₀|hl)|hr)
    · exact h.exterior j hz (.inr h₀)
    · exact h.exterior j hz (.inl (.inl hl.1))
    exact h.exterior j hz (.inl (.inr hr.1))
  have he (j : Bool) : Disjoint (g.cut j) (g.rest j) :=
    disjoint_left.mpr fun _ hc hr => hr.2 (subset_closure hc)
  have hf : Disjoint (g.cut false) (g.joint ∪ g.rest false ∪ g.rest true) :=
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨(h.central false).mono_left (hw false),he false⟩,h.disjoint.mono (hw false) sdiff_subset⟩
  have ht : Disjoint (g.cut true) (g.joint ∪ g.rest false ∪ g.rest true) :=
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨(h.central true).mono_left (hw true),h.disjoint.symm.mono (hw true) sdiff_subset⟩,he true⟩
  have hu : Disjoint g.marks (g.joint ∪ g.rest false ∪ g.rest true) :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hf,hd false⟩,
      disjoint_union_left.mpr ⟨ht,hd true⟩⟩
  cases i
  · exact hu
  rw [union_right_comm]
  exact hu

theorem rest_regions (i : Bool) (hm : Region g.marks) (hj : Region g.joint)
    (hu : Region U) (hv : Region V) (hi : U ⊆ g.rest i) (hk : V ⊆ g.rest (!i)) :
    RecordedWindows g.marks g.joint U V := by
  have hd : Disjoint (g.wing i) (g.wing (!i)) := by
    cases i
    · exact h.disjoint
    exact h.disjoint.symm
  have hl : U ⊆ g.wing i := hi.trans sdiff_subset
  have hr : V ⊆ g.wing (!i) := hk.trans sdiff_subset
  exact ⟨hm,hj,hu,hv,(h.marks_untouched i).mono_right
    (union_subset_union (union_subset_union Subset.rfl hi) hk),
    (h.central _).symm.mono_right hl,(h.central _).symm.mono_right hr,hd.mono hl hr⟩

theorem far_addition (i : Bool) (hm : Region g.marks) (hj : Region g.joint)
    (hn : Region (g.near i)) (ho : Region (g.farOther i)) (hf : Region (g.far i)) :
    Addition g.marks g.joint (g.near i) (g.farOther i) (g.far i) := by
  have hr := h.rest_regions i hm hj hf ho (h.far_rest i) (h.other_rest i)
  exact ⟨h.rest_regions i hm hj hn ho (h.near_rest i) (h.other_rest i),hf,
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨disjoint_union_right.mpr ⟨hr.prior_left.symm,hr.base_left.symm⟩,
        disjoint_left.mpr fun _ ha hb => ha.2 (subset_closure hb.1)⟩,hr.gap⟩⟩

end Cuts
end UniqueCFT.Entropy.Sweep.Curve.Gate
end
