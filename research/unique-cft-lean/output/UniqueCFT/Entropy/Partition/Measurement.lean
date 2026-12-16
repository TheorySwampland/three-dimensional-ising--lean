module

public import UniqueCFT.Entropy.Partition.Law
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recording exterior blocks and recording a through-cut have different
costs. For the latter the complement is taken after removing every record,
so previously measured guards are absent from the remaining environment. -/

@[expose] public section
namespace UniqueCFT.Entropy.Partition

open Finset

variable {ι : Type*} [DecidableEq ι] {S : Finset ι → Finset ι → ℝ}
    {U Z E A B : Finset ι}

theorem info_symm (S : Finset ι → Finset ι → ℝ) (Z A B : Finset ι) :
    info S Z A B = info S Z B A := cmi_symm _ _ _ _

namespace Law

variable (h : Law U S)

include h

theorem info_eq (hZ : Z ⊆ U) (A B : Finset ι) :
    info S Z A B = S Z A + S Z B - S Z (A ∪ B) := by
  simp [info, cmi, h.empty Z hZ]

theorem mono (hZ : Z ⊆ U) {A' B' : Finset ι} (ha : A ⊆ A') (hb : B ⊆ B')
    (hd : Disjoint A' B') : info S Z A B ≤ info S Z A' B' :=
  (h.submodular Z hZ).cmi_mono ha hb hd

theorem gain_nonneg (hZ : Z ⊆ U) (hE : E ⊆ U \ Z) (hA : A ⊆ U \ (Z ∪ E)) :
    0 ≤ S Z A - S (Z ∪ E) A := by
  have he := h.gain_mono hZ hE (empty_subset _) hA
  rwa [h.empty Z hZ, h.empty _ (union_subset hZ (hE.trans sdiff_subset)), sub_zero] at he

/-- Recording a separate exterior block costs at most its information
with the opposite wing. -/
theorem exterior (hZ : Z ⊆ U) (hE : E ⊆ U \ Z) (hA : A ⊆ U \ (Z ∪ E))
    (hB : B ⊆ U \ (Z ∪ E)) :
    info S Z A B ≤ info S (Z ∪ E) A B + info S Z E B := by
  rw [h.info_eq hZ A B, h.info_eq (union_subset hZ (hE.trans sdiff_subset)) A B]
  linarith only [h.gain_mono hZ hE subset_union_left (union_subset hA hB), h.gain_le hZ hE hB]

/-- Forgetting a distant set of records costs at most the information
between its unmeasured sites and the two wings together. -/
theorem forget (hZ : Z ⊆ U) (hE : E ⊆ U \ Z) (hA : A ⊆ U \ (Z ∪ E))
    (hB : B ⊆ U \ (Z ∪ E)) :
    info S (Z ∪ E) A B ≤ info S Z A B + info S Z E (A ∪ B) := by
  rw [h.info_eq hZ A B, h.info_eq (union_subset hZ (hE.trans sdiff_subset)) A B]
  linarith only [h.gain_nonneg hZ hE hA, h.gain_nonneg hZ hE hB,
    h.gain_le hZ hE (union_subset hA hB)]

private theorem complement (hZ : Z ⊆ U) (hE : E ⊆ U \ Z) (hA : A ⊆ U \ (Z ∪ E)) :
    S Z (A ∪ E) - S (Z ∪ E) A =
      S Z ((U \ (Z ∪ E)) \ A) - S (Z ∪ E) ((U \ (Z ∪ E)) \ A) := by
  have hp := h.pure Z hZ (A ∪ E) ((U \ (Z ∪ E)) \ A)
    (by grind [Finset.disjoint_left]) (by ext i; grind)
  have hq := h.pure _ (union_subset hZ (hE.trans sdiff_subset)) A _
    disjoint_sdiff_self_right (union_sdiff_of_subset hA)
  rw [hp, hq]

/-- Exact pure-state chain identity for the loss at a measured through-cut. -/
theorem cut_identity (hZ : Z ⊆ U) (hE : E ⊆ U \ Z) (hA : A ⊆ U \ (Z ∪ E))
    (hB : B ⊆ U \ (Z ∪ E)) :
    info S Z (A ∪ E) B - info S (Z ∪ E) A B =
      (S Z B - S (Z ∪ E) B) +
      (S Z ((U \ (Z ∪ E)) \ A) - S (Z ∪ E) ((U \ (Z ∪ E)) \ A)) -
      (S Z ((U \ (Z ∪ E)) \ (A ∪ B)) - S (Z ∪ E) ((U \ (Z ∪ E)) \ (A ∪ B))) := by
  rw [h.info_eq hZ, h.info_eq (union_subset hZ (hE.trans sdiff_subset)),
    show A ∪ E ∪ B = A ∪ B ∪ E by ac_rfl, ← h.complement hZ hE hA,
    ← h.complement hZ hE (union_subset hA hB)]
  ring

/-- A local record is bounded by keeping its sites in the corresponding
unmeasured wing. This direction is free of any separation error. -/
theorem local_record (hZ : Z ⊆ U) (hE : E ⊆ U \ Z) (hA : A ⊆ U \ (Z ∪ E))
    (hB : B ⊆ U \ (Z ∪ E)) : info S (Z ∪ E) A B ≤ info S Z (A ∪ E) B := by
  apply sub_nonneg.mp
  rw [h.cut_identity hZ hE hA hB]
  have hs : (U \ (Z ∪ E)) \ (A ∪ B) ⊆ (U \ (Z ∪ E)) \ A := by grind
  exact sub_nonneg.mpr ((h.gain_mono hZ hE hs sdiff_subset).trans
    (le_add_of_nonneg_left (h.gain_nonneg hZ hE hB)))

/-- A measured cut costs at most twice its information with the rest
of the remaining environment outside its own wing. -/
theorem cut (hZ : Z ⊆ U) (hE : E ⊆ U \ Z) (hA : A ⊆ U \ (Z ∪ E))
    (hB : B ⊆ U \ (Z ∪ E)) (hd : Disjoint A B) :
    info S Z (A ∪ E) B ≤ info S (Z ∪ E) A B + 2 * info S Z E ((U \ (Z ∪ E)) \ A) := by
  have hs : B ⊆ (U \ (Z ∪ E)) \ A := by grind [Finset.disjoint_left]
  have hn : (U \ (Z ∪ E)) \ (A ∪ B) ⊆ U \ (Z ∪ E) := sdiff_subset
  have hu := h.gain_le hZ hE (show (U \ (Z ∪ E)) \ A ⊆ U \ (Z ∪ E) from sdiff_subset)
  linarith only [h.cut_identity hZ hE hA hB, h.gain_mono hZ hE hs sdiff_subset, hu,
    h.gain_nonneg hZ hE hn]

end Law
end UniqueCFT.Entropy.Partition
