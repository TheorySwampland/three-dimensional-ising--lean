module

public import UniqueCFT.Model.Loop.GateWindow
public import UniqueCFT.Model.Loop.PinCongr
public import UniqueCFT.Lattice.Curve.Addition

/-! The local arms include the through-cuts and both outer guards.
Split off their records in the order left then right. The remaining
open arm excludes the closure of its cut. -/

@[expose] public section
namespace UniqueCFT.Entropy.Sweep.Curve.Gate

open Set

variable {g : Gate} {P : Set ℂ}

namespace Cuts

variable (h : g.Cuts P)

include h

theorem across (i : Bool) : Disjoint (g.wing i) (g.wing (!i)) := by
  cases i
  · exact h.disjoint
  · exact h.disjoint.symm

theorem guards_wing (i j : Bool) : Disjoint (g.guard i) (g.wing j) := by
  apply disjoint_left.mpr
  intro z hz he
  apply h.exterior i hz
  cases j
  · exact .inl (.inl he)
  · exact .inl (.inr he)

theorem guard_joint (i : Bool) : Disjoint (g.guard i) g.joint :=
  disjoint_left.mpr fun _ hz he => h.exterior i hz (.inr he)

theorem restore_joint (i : Bool) : Disjoint (g.restore i) g.joint :=
  disjoint_union_left.mpr ⟨(h.central i).mono_left (h.keep_inside i),h.guard_joint i⟩

theorem restore_gap : Disjoint (g.restore false) (g.restore true) :=
  disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨h.disjoint.mono (h.keep_inside false) (h.keep_inside true),
      (h.guards_wing true false).symm.mono_left (h.keep_inside false)⟩,
      disjoint_union_right.mpr ⟨(h.guards_wing false true).mono_right (h.keep_inside true),
        h.guards⟩⟩

theorem cut_wing (i : Bool) : g.cut i ⊆ g.wing i :=
  (h.cut_inside i).trans (h.keep_inside i)

theorem mark_inside (i : Bool) : g.mark i ⊆ g.restore i :=
  union_subset_union (h.cut_inside i) Subset.rfl

theorem mark_near (i : Bool) : Disjoint (g.mark i) (g.near i) :=
  disjoint_union_left.mpr ⟨disjoint_left.mpr fun _ h₁ h₂ => h₂.2 (subset_closure h₁),
    (h.guards_wing i i).mono_right (sdiff_subset.trans (h.keep_inside i))⟩

theorem near_mark (hb : g.Bounded) (i : Bool) :
    OffSeam (g.near i ∪ g.mark i) (g.restore i) := by
  rw [mark,← union_assoc]
  exact (OffSeam.remove (hb.cut i) (h.cut_inside i)).union (.refl _)

theorem restore_windows (hb : g.Bounded) :
    RecordedWindows ∅ g.joint (g.restore false) (g.restore true) :=
  ⟨.empty,hb.joint,hb.restore false,hb.restore true,empty_disjoint _,
    (h.restore_joint false).symm,(h.restore_joint true).symm,h.restore_gap⟩

theorem first_side (hb : g.Bounded) :
    Addition ∅ g.joint (g.near false) (g.restore true) (g.mark false) := by
  have hn : g.near false ⊆ g.restore false := sdiff_subset.trans subset_union_left
  have hm := h.mark_inside false
  exact ⟨⟨.empty,hb.joint,hb.near false,hb.restore true,empty_disjoint _,
      (h.restore_joint false).symm.mono_right hn,(h.restore_joint true).symm,
      h.restore_gap.mono_left hn⟩,hb.mark false,
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨disjoint_union_right.mpr ⟨disjoint_empty _,(h.restore_joint false).mono_left hm⟩,
        h.mark_near false⟩,h.restore_gap.mono_left hm⟩⟩

theorem second_side (hb : g.Bounded) :
    Addition (g.mark false) g.joint (g.near true) (g.near false) (g.mark true) := by
  have hn (i : Bool) : g.near i ⊆ g.restore i := sdiff_subset.trans subset_union_left
  have hm := h.mark_inside false
  have hm' := h.mark_inside true
  have hj := h.restore_joint
  have hg := h.restore_gap
  exact ⟨⟨hb.mark false,hb.joint,hb.near true,hb.near false,
      disjoint_union_right.mpr ⟨disjoint_union_right.mpr
        ⟨(hj false).mono_left hm,hg.mono hm (hn true)⟩,h.mark_near false⟩,
      (hj true).symm.mono_right (hn true),(hj false).symm.mono_right (hn false),
      hg.symm.mono (hn true) (hn false)⟩,hb.mark true,
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨disjoint_union_right.mpr ⟨hg.symm.mono hm' hm,(hj true).mono_left hm'⟩,
        h.mark_near true⟩,hg.symm.mono hm' (hn false)⟩⟩

end Cuts
end UniqueCFT.Entropy.Sweep.Curve.Gate
