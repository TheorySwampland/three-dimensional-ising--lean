module

public import UniqueCFT.Model.Loop.Admit

/-!
The classical marks remain separated from the entire central quantum
region. These distances hold on the full closures of the open windows
after the exceptional curves have been discarded.
-/

@[expose] public section
namespace UniqueCFT.Entropy.Sweep.Curve.Gate

open Set Narrow

variable {g : Gate} {A B C : Set ℂ} {P : Set ℂ}

private theorem shrink_right (h : g.separated A B) (hi : C ⊆ B) : g.separated A C := by
  rcases h with h|h
  · exact Or.inl fun x hx hs => ⟨(h x hx hs).1,fun y hy => (h x hx hs).2 y (hi hy)⟩
  exact Or.inr fun y hy => h y (hi hy)

private theorem cut_joint_subset (h : g.Cuts P) (i : Bool) :
    g.joint ⊆ (g.guard i ∪ g.wing i)ᶜ := by
  intro z hz hw
  rcases hw with hw|hw
  · exact h.exterior i hw (Or.inr hz)
  exact disjoint_left.mp (h.central i) hw hz

namespace Cuts

variable (h : g.Cuts P) (hs : CurveCover g.seam) (ho : g.Regions)
include h hs ho

theorem guard_joint_gap (i : Bool) :
    Disjoint (closure (g.inner.guard i)) (closure g.inner.joint) :=
  (shrink_right (h.inner.guard_free i) subset_union_right).closure
    (ho.boundary hs) isOpen_interior (collect_open fun _ _ => isOpen_interior)

theorem cut_joint (i : Bool) :
    Disjoint (closure (g.inner.cut i)) (closure g.inner.joint) :=
  (shrink_right (h.inner.cut_free i) (cut_joint_subset h.inner i)).closure
    (ho.boundary hs) isOpen_interior (collect_open fun _ _ => isOpen_interior)

theorem mark_joint (i : Bool) :
    Disjoint (closure (g.inner.mark i)) (closure g.inner.joint) := by
  rw [mark,closure_union]
  exact disjoint_union_left.mpr ⟨h.cut_joint hs ho i,h.guard_joint_gap hs ho i⟩

theorem marks_joint : Disjoint (closure g.inner.marks) (closure g.inner.joint) := by
  rw [marks,closure_union]
  exact disjoint_union_left.mpr ⟨h.mark_joint hs ho _,h.mark_joint hs ho _⟩

theorem guards_joint_gap : Disjoint (closure g.inner.guards) (closure g.inner.joint) := by
  rw [Gate.guards,closure_union]
  exact disjoint_union_left.mpr ⟨h.guard_joint_gap hs ho _,h.guard_joint_gap hs ho _⟩

theorem priorCut_joint (i : Bool) :
    Disjoint (closure (g.inner.priorCut i)) (closure g.inner.joint) := by
  cases i
  · exact h.guards_joint_gap hs ho
  rw [priorCut,ite_eq_left rfl,closure_union]
  exact disjoint_union_left.mpr ⟨h.guards_joint_gap hs ho,h.cut_joint hs ho _⟩

theorem priorGuard_joint (i : Bool) :
    Disjoint (closure (g.inner.priorGuard i)) (closure g.inner.joint) := by
  cases i
  · simp [priorGuard]
  exact h.guard_joint_gap hs ho _

end Cuts
end UniqueCFT.Entropy.Sweep.Curve.Gate
