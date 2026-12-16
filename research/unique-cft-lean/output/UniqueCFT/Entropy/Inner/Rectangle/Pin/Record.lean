module

public import UniqueCFT.Entropy.Inner.Rectangle.Pin.Two
import Mathlib.Tactic.Linarith

/-! Read both exterior guards before any interior band. The conditioning
set stays outside all record sets throughout. -/

@[expose] public section
namespace UniqueCFT.Entropy.Partition

open Finset

variable {ι : Type*} [DecidableEq ι] {S : Finset ι → Finset ι → ℝ}
    {U A B J A' B' G H : Finset ι} {E F : Bool → Finset ι} {e : ℝ}

def bands (E : Bool → Finset ι) := E true ∪ E false

def cutRecord (G H : Finset ι) (E F : Bool → Finset ι) :=
  G ∪ H ∪ bands E ∪ bands F

namespace ConditionalCut

variable (p : ConditionalCut U S A B J A' B' G H E F e)
include p

theorem bands_left : bands E ⊆ A' := union_subset (p.cut_left true) (p.cut_left false)

theorem bands_right : bands F ⊆ B' := union_subset (p.cut_right true) (p.cut_right false)

theorem guards_sub : G ∪ H ⊆ U :=
  union_subset (p.guard_left.trans sdiff_subset) (p.guard_right.trans sdiff_subset)

theorem record_sub : cutRecord G H E F ⊆ U :=
  union_subset (union_subset p.guards_sub (p.bands_left.trans (p.keep_left.trans p.left)))
    (p.bands_right.trans (p.keep_right.trans p.right))

theorem cond_guard : J ⊆ U \ (G ∪ H) := by
  have h₁ := p.cond
  have h₂ := p.guard_cost_left.disjoint
  have h₃ := p.guard_cost_right.disjoint
  grind [Finset.disjoint_left]

theorem cond_record : J ⊆ U \ cutRecord G H E F := by
  have h₁ := p.cond_guard
  have h₂ := p.aj.mono_left (p.bands_left.trans p.keep_left)
  have h₃ := p.bj.mono_left (p.bands_right.trans p.keep_right)
  unfold cutRecord
  grind [Finset.disjoint_left]

theorem pay_guards (h : Law U S) :
    cmi (S ∅) A J B ≤ pending S A J B (G ∪ H) + 2*e := by
  have hp := h.pending_guard (empty_subset U) (J := J) (by simpa using p.cond)
    p.left p.right p.guard_left p.guard_cost_left
  have hh := p.guard_right
  rw [union_comm A B] at hh
  have hj : J ⊆ U \ G := by have := p.cond_guard; grind
  have hq := h.pending_guard (p.guard_left.trans sdiff_subset) hj
    p.right p.left hh p.guard_cost_right
  rw [empty_union,pending_empty] at hp
  rw [pending_symm, pending_symm S B J A (G ∪ H)] at hq
  linarith only [hp,hq]

theorem pay_bands (h : Law U S) :
    pending S A J B (G ∪ H) ≤ pending S A J B (cutRecord G H E F) + 8*e := by
  have hp := h.read_side p.guards_sub p.cond_guard p.left p.right
    (disjoint_union_right.mpr ⟨p.ab,p.aj⟩) subset_union_left
    (fun i => (p.cut_left i).trans p.keep_left) p.cut_cost_left
  have hz := union_subset p.guards_sub (p.bands_left.trans (p.keep_left.trans p.left))
  have hj : J ⊆ U \ (G ∪ H ∪ bands E) := by
    have := p.cond_record
    unfold cutRecord at this
    grind
  have hq := h.read_side hz hj p.right p.left
    (disjoint_union_right.mpr ⟨p.ab.symm,p.bj⟩)
    (show H ⊆ G ∪ H ∪ bands E from subset_union_right.trans subset_union_left)
    (fun i => (p.cut_right i).trans p.keep_right) p.cut_cost_right
  rw [pending_symm, pending_symm S B J A (G ∪ H ∪ bands E ∪ (F true ∪ F false))] at hq
  change _ ≤ pending S A J B (G ∪ H ∪ bands E) + _ at hp
  change _ ≤ pending S A J B (cutRecord G H E F) + _ at hq
  linarith only [hp,hq]

theorem pay_remote (h : Law U S) :
    pending S A J B (cutRecord G H E F) ≤ pending S A' J B' (cutRecord G H E F) + 2*e :=
  h.trim_sides p.record_sub p.cond_record p.keep_left p.keep_right
    (show bands E ⊆ cutRecord G H E F from subset_union_right.trans subset_union_left)
    (show bands F ⊆ cutRecord G H E F from subset_union_right) p.far_left p.far_right

end ConditionalCut
end UniqueCFT.Entropy.Partition
