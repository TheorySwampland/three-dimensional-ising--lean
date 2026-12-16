module

public import UniqueCFT.Entropy.Inner.Rectangle.Pin.Remaining
import Mathlib.Tactic.Linarith

/-! The two protected cuts of each wing may be measured in either
order after their common guards. Restoring all records to their
respective retained wings costs no additional information. -/

@[expose] public section
namespace UniqueCFT.Entropy.Partition.Law

open Finset

variable {ι : Type*} [DecidableEq ι] {S : Finset ι → Finset ι → ℝ}
    {U Z A B J G H : Finset ι} {E : Bool → Finset ι} {e : ℝ}
    (h : Law U S)

include h

theorem read_side (hZ : Z ⊆ U) (hJ : J ⊆ U \ Z)
    (hA : A ⊆ U) (hB : B ⊆ U) (hd : Disjoint A (B ∪ J))
    (hG : G ⊆ Z) (hE : ∀ i, E i ⊆ A)
    (hc : ∀ i, Budget U S (E i) (U \ (G ∪ A)) e) :
    pending S A J B Z ≤ pending S A J B (Z ∪ (E true ∪ E false)) + 4*e := by
  have ht := h.pending_cut hZ hJ hA hB hd hG (hE true) (hc true)
  have hz := union_subset hZ ((hE true).trans hA)
  have hj : J ⊆ U \ (Z ∪ E true) := by
    have := hE true
    grind [Finset.disjoint_left]
  have hf := h.pending_cut hz hj hA hB hd (hG.trans subset_union_left) (hE false) (hc false)
  rw [union_assoc] at hf
  linarith only [ht,hf]

theorem restore_sides (hA : A ⊆ U) (hB : B ⊆ U) (hJ : J ⊆ U)
    (hd : Disjoint A B) (ha : Disjoint A J) (hb : Disjoint B J) (hg : G ⊆ A) (hh : H ⊆ B) :
    pending S A J B (G ∪ H) ≤ cmi (S ∅) A J B := by
  have h₁ := h.pending_restore (empty_subset U) (J := J) (by simpa using hJ)
    hA hB (disjoint_union_right.mpr ⟨hd,ha⟩) hg
  have hg' := hg.trans hA
  have h₂ := h.pending_restore hg' (J := J) (by grind [Finset.disjoint_left])
    hB hA (disjoint_union_right.mpr ⟨hd.symm,hb⟩) hh
  rw [empty_union, pending_empty] at h₁
  rw [pending_symm, pending_symm S B J A G] at h₂
  exact h₂.trans h₁

theorem trim_sides {A' B' F : Finset ι} (hZ : Z ⊆ U) (hJ : J ⊆ U \ Z)
    (ha : A' ⊆ A) (hb : B' ⊆ B) {E : Finset ι} (he : E ⊆ Z) (hf : F ⊆ Z)
    (hc : Budget U S (A \ A') ((A' \ E) ∪ B ∪ J) e)
    (hd : Budget U S (B \ B') ((B' \ F) ∪ A ∪ J) e) :
    pending S A J B Z ≤ pending S A' J B' Z + 2*e := by
  have hv : Budget U S (B \ B') ((B' \ F) ∪ A' ∪ J) e := by
    have he' : B' \ F ∪ A' ∪ J ⊆ B' \ F ∪ A ∪ J := by grind
    refine ⟨hd.disjoint.mono_right he',fun W hW => ?_⟩
    exact (h.mono hW le_rfl (by grind)
      (hd.disjoint.mono sdiff_subset sdiff_subset)).trans (hd.bound W hW)
  have h₁ := h.pending_trim hZ hJ ha he hc
  have h₂ := h.pending_trim hZ hJ hb hf hv
  rw [pending_symm, pending_symm S B' J A' Z] at h₂
  linarith only [h₁,h₂]

end UniqueCFT.Entropy.Partition.Law
