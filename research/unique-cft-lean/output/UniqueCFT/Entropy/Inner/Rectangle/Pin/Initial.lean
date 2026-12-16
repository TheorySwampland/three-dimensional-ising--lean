module

public import UniqueCFT.Entropy.Inner.Rectangle.Pin.Result
import Mathlib.Tactic.Linarith

/-! A common initial pinning simply changes the ambient law. After
restoring the two guarded wings, removing that initial record costs
at most its ordinary information with the two wings and conditioner. -/

@[expose] public section
namespace UniqueCFT.Entropy.Partition

open Finset

variable {ι : Type*} [DecidableEq ι] {S : Finset ι → Finset ι → ℝ}
    {U Z W A B J G H A' B' : Finset ι} {E F : Bool → Finset ι} {e c : ℝ}

def after (S : Finset ι → Finset ι → ℝ) (W Z : Finset ι) := S (W ∪ Z)

@[simp] theorem after_empty (S : Finset ι → Finset ι → ℝ) (W : Finset ι) :
    after S W ∅ = S W := by rw [after,union_empty]

theorem Law.after (h : Law U S) (hw : W ⊆ U) :
    Law (U \ W) (Partition.after S W) where
  empty Z hZ := h.empty _ (union_subset hw (hZ.trans sdiff_subset))
  pure Z hZ := by
    rw [Partition.after, show (U \ W) \ Z = U \ (W ∪ Z) by ext; grind]
    exact h.pure _ (union_subset hw (hZ.trans sdiff_subset))
  submodular Z hZ := h.submodular _ (union_subset hw (hZ.trans sdiff_subset))
  gain_le := by
    intro Z E A hZ hE hA
    rw [info,Partition.after,Partition.after,← union_assoc]
    exact h.gain_le (union_subset hw (hZ.trans sdiff_subset))
      (show E ⊆ U \ (W ∪ Z) by grind) (by grind)
  gain_mono := by
    intro Z E A B hZ hE hAB hB
    rw [Partition.after,Partition.after,← union_assoc]
    exact h.gain_mono (union_subset hw (hZ.trans sdiff_subset))
      (show E ⊆ U \ (W ∪ Z) by grind) hAB (by grind)

theorem Budget.after (h : Budget U S A B e) (hw : W ⊆ U) :
    Budget (U \ W) (Partition.after S W) (A \ W) (B \ W) e := by
  refine ⟨h.disjoint.mono sdiff_subset sdiff_subset, fun Z hZ => ?_⟩
  rw [show (A \ W) \ Z = A \ (W ∪ Z) by ext; grind,
    show (B \ W) \ Z = B \ (W ∪ Z) by ext; grind]
  exact h.bound _ (union_subset hw (hZ.trans sdiff_subset))

theorem Law.conditional_forget (h : Law U S) (hZ : Z ⊆ U)
    (hW : W ⊆ U \ Z) (hA : A ⊆ U \ (Z ∪ W)) (hB : B ⊆ U \ (Z ∪ W))
    (hJ : J ⊆ U \ (Z ∪ W)) :
    cmi (S (Z ∪ W)) A J B ≤ cmi (S Z) A J B + info S Z W (A ∪ J ∪ B) := by
  have ht := h.gain_le hZ hW (union_subset (union_subset hA hJ) hB)
  have hp := h.gain_mono hZ hW subset_union_right (union_subset hA hJ)
  have he := h.gain_nonneg hZ hW (union_subset hJ hB)
  unfold cmi
  linarith only [ht,hp,he]

theorem Law.conditional_cut_pinned (h : Law U S) (hw : W ⊆ U)
    (p : ConditionalCut (U \ W) (Partition.after S W) A B J A' B' G H E F e)
    (hf : Budget U S W (A' ∪ G ∪ J ∪ (B' ∪ H)) c) :
    cmi (S W) A J B ≤ cmi (S ∅) (A' ∪ G) J (B' ∪ H) + 12 * e + c := by
  have h₁ := (h.after hw).conditional_cut p
  rw [after_empty] at h₁
  have hA := union_subset (p.keep_left.trans p.left) (p.guard_left.trans sdiff_subset)
  have hB := union_subset (p.keep_right.trans p.right) (p.guard_right.trans sdiff_subset)
  have h₂ := h.conditional_forget (empty_subset U) (W := W) (by simpa using hw)
    (A := A' ∪ G) (B := B' ∪ H) (J := J) (by simpa using hA) (by simpa using hB)
    (by simpa using p.cond)
  rw [empty_union] at h₂
  have h₃ := hf.bound ∅ (empty_subset _)
  rw [sdiff_empty,sdiff_empty] at h₃
  linarith only [h₁,h₂,h₃]

end UniqueCFT.Entropy.Partition
