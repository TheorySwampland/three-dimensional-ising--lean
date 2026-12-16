module

public import UniqueCFT.Entropy.Inner.Rectangle.Pin.Record
public import UniqueCFT.Entropy.Inner.Rectangle.Pin.Split
import Mathlib.Tactic.Linarith

/-! Restoring the two near wings gives the conditional bound with
constant twelve. Splitting the top and bottom thereafter contributes
at most their single mutual information. -/

@[expose] public section
namespace UniqueCFT.Entropy.Partition

open Finset

variable {ι : Type*} [DecidableEq ι] {S : Finset ι → Finset ι → ℝ}
    {U A B J A' B' G H : Finset ι} {E F : Bool → Finset ι} {e : ℝ}

theorem ConditionalCut.restore (p : ConditionalCut U S A B J A' B' G H E F e)
    (h : Law U S) :
    pending S A' J B' (cutRecord G H E F) ≤ cmi (S ∅) (A' ∪ G) J (B' ∪ H) := by
  have hg := disjoint_union_right.mp p.guard_cost_left.disjoint
  have hh := disjoint_union_right.mp p.guard_cost_right.disjoint
  have hd : Disjoint (A' ∪ G) (B' ∪ H) :=
    disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨p.ab.mono p.keep_left p.keep_right,hh.1.symm.mono_left p.keep_left⟩,
        disjoint_union_right.mpr ⟨hg.1.mono_right p.keep_right,p.guards⟩⟩
  have h₁ := h.restore_sides
    (union_subset (p.keep_left.trans p.left) (p.guard_left.trans sdiff_subset))
    (union_subset (p.keep_right.trans p.right) (p.guard_right.trans sdiff_subset)) p.cond hd
    (disjoint_union_left.mpr ⟨p.aj.mono_left p.keep_left,hg.2⟩)
    (disjoint_union_left.mpr ⟨p.bj.mono_left p.keep_right,hh.2⟩)
    (show G ∪ bands E ⊆ A' ∪ G from
      union_subset subset_union_right (p.bands_left.trans subset_union_left))
    (show H ∪ bands F ⊆ B' ∪ H from
      union_subset subset_union_right (p.bands_right.trans subset_union_left))
  have hz : G ∪ bands E ∪ (H ∪ bands F) = cutRecord G H E F := by unfold cutRecord; ac_rfl
  have hG : G ⊆ cutRecord G H E F :=
    (subset_union_left.trans subset_union_left).trans subset_union_left
  have hH : H ⊆ cutRecord G H E F :=
    (subset_union_right.trans subset_union_left).trans subset_union_left
  rw [hz,pending,show (A' ∪ G) \ cutRecord G H E F = A' \ cutRecord G H E F by ext; grind,
    show (B' ∪ H) \ cutRecord G H E F = B' \ cutRecord G H E F by ext; grind] at h₁
  exact h₁

theorem Law.conditional_cut (h : Law U S)
    (p : ConditionalCut U S A B J A' B' G H E F e) :
    cmi (S ∅) A J B ≤ cmi (S ∅) (A' ∪ G) J (B' ∪ H) + 12 * e := by
  linarith only [p.pay_guards h,p.pay_bands h,p.pay_remote h,p.restore h]

end UniqueCFT.Entropy.Partition
