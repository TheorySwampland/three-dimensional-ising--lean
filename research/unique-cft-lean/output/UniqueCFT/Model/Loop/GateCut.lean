module

public import UniqueCFT.Model.Loop.GateGuard
public import UniqueCFT.Model.Loop.GateFar

/-! The side records are removed in reverse order. At that point the
two ends of a through-cut are already protected. This gives a positive
gap both to the opposite wing and to the entire unread exterior. -/

@[expose] public section
namespace UniqueCFT.Entropy.Sweep.Curve.Gate.Cuts

open Set Narrow

variable {g : Gate} {P : Set ℂ} (h : g.Cuts P) (w : g.Bounded)

theorem cutOther_subset (g : Gate) (i : Bool) : g.cutOther i ⊆ g.wing (!i) := by
  cases i
  · exact Subset.rfl
  · exact sdiff_subset

theorem guard_prior (g : Gate) (i : Bool) : g.guard i ⊆ g.priorCut i := by
  cases i
  · exact subset_union_left
  · exact subset_union_right.trans subset_union_left

theorem cut_disjoint_rest (g : Gate) (i : Bool) : Disjoint (g.cut i) (g.rest i) :=
  disjoint_left.mpr fun _ h₁ h₂ => h₂.2 (subset_closure h₁)

include h

theorem cut_prior_free (i : Bool) :
    Disjoint (g.priorCut i) (g.joint ∪ g.wing i ∪ g.cutOther i) := by
  have hg : Disjoint g.guards (g.joint ∪ g.wing i ∪ g.cutOther i) :=
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨h.guards_joint,h.guards_wings i⟩,
      (h.guards_wings (!i)).mono_right (cutOther_subset g i)⟩
  cases i
  · exact hg
  exact disjoint_union_left.mpr ⟨hg,disjoint_union_right.mpr
    ⟨disjoint_union_right.mpr ⟨(h.central false).mono_left (h.cut_wing false),
      h.disjoint.mono_left (h.cut_wing false)⟩,cut_disjoint_rest g false⟩⟩

include w

theorem cut_addition (i : Bool) :
    Addition (g.priorCut i) g.joint (g.rest i) (g.cutOther i) (g.cut i) := by
  have hf := h.cut_prior_free i
  have hi := cutOther_subset g i
  have hu : g.rest i ⊆ g.wing i := sdiff_subset
  have hp := hf.symm.mono_left ((h.cut_wing i).trans
    (subset_union_right.trans subset_union_left))
  exact ⟨⟨w.priorCut i,w.joint,w.rest i,w.cutOther i,
      hf.mono_right (union_subset_union (union_subset_union Subset.rfl hu) Subset.rfl),
      (h.central i).symm.mono_right hu,(h.central (!i)).symm.mono_right hi,
      (h.across i).mono hu hi⟩,w.cut i,disjoint_union_right.mpr
    ⟨disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨hp,(h.central i).mono_left (h.cut_wing i)⟩,cut_disjoint_rest g i⟩,
      (h.across i).mono (h.cut_wing i) hi⟩⟩

theorem cut_full (i : Bool) :
    RecordedWindows (g.priorCut i) g.joint (g.wing i) (g.cutOther i) :=
  ⟨w.priorCut i,w.joint,w.wing i,w.cutOther i,h.cut_prior_free i,(h.central i).symm,
    (h.central (!i)).symm.mono_right (cutOther_subset g i),
    (h.across i).mono_right (cutOther_subset g i)⟩

theorem cut_opposite_gap (hs : CurveCover g.seam) (i : Bool) :
    Disjoint (closure (g.joint ∪ g.cutOther i)) (closure (g.cut i)) := by
  have hd : Disjoint (g.guard i ∪ g.wing i) (g.joint ∪ g.cutOther i) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨h.guard_joint i,
      (h.guards_wing i (!i)).mono_right (cutOther_subset g i)⟩,
      disjoint_union_right.mpr ⟨h.central i,(h.across i).mono_right (cutOther_subset g i)⟩⟩
  have hi : g.joint ∪ g.cutOther i ⊆ (g.guard i ∪ g.wing i)ᶜ :=
    fun _ hz => disjoint_left.mp hd.symm hz
  exact (((h.cut_free i).shrink Subset.rfl hi).closure hs (w.cut i).isOpen
    (w.joint.union (w.cutOther i)).isOpen).symm

theorem cut_exterior_gap (hs : CurveCover g.seam) (i : Bool) :
    Disjoint (closure (g.cut i))
      (closure (closure (g.priorCut i ∪ g.cut i ∪ (g.joint ∪ g.rest i)))ᶜ) := by
  let S := g.priorCut i ∪ g.cut i ∪ (g.joint ∪ g.rest i)
  have hg : g.guard i ⊆ S := (guard_prior g i).trans
    (subset_union_left.trans subset_union_left)
  have ht : g.rest i ∪ g.cut i ⊆ S := union_subset
    (subset_union_right.trans subset_union_right) (subset_union_right.trans subset_union_left)
  have hh : closure (g.wing i) ⊆ closure S :=
    ((OffSeam.remove (w.cut i) (h.cut_wing i)).symm.closure_le (w.wing i).isOpen).trans
      (closure_mono ht)
  have hsub : g.guard i ∪ g.wing i ⊆ closure S :=
    union_subset (hg.trans subset_closure) (subset_closure.trans hh)
  exact ((h.cut_free i).shrink Subset.rfl (compl_subset_compl.mpr hsub)).closure hs
    (w.cut i).isOpen isClosed_closure.isOpen_compl

end UniqueCFT.Entropy.Sweep.Curve.Gate.Cuts
