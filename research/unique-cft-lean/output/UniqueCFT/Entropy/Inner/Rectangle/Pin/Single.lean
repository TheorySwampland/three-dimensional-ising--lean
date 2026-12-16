module

public import UniqueCFT.Entropy.Inner.Rectangle.Pin.Data
import Mathlib.Tactic.Linarith

/-! Conditional analogues of reading and forgetting a record. Restoring
a local record to its wing has no cost, even with a third unmeasured
conditioning set. -/

@[expose] public section
namespace UniqueCFT.Entropy.Partition

open Finset

variable {ι : Type*} [DecidableEq ι] {S : Finset ι → Finset ι → ℝ}
    {U Z E A B J : Finset ι}

theorem cmi_eq_info (S : Finset ι → Finset ι → ℝ) (Z A J B : Finset ι) :
    cmi (S Z) A J B = info S Z A (J ∪ B) - info S Z A J := by
  unfold info
  have he := cmi_chain (S Z) A ∅ J B
  rw [empty_union] at he
  linarith only [he]

namespace Law

variable (h : Law U S)
include h

/-- Read an exterior region touching the first wing. Only its information
with the other wing and the conditioner is needed. -/
theorem conditional_exterior (hZ : Z ⊆ U) (hE : E ⊆ U \ Z)
    (hA : A ⊆ U \ (Z ∪ E)) (hB : B ⊆ U \ (Z ∪ E)) (hJ : J ⊆ U \ (Z ∪ E)) :
    cmi (S Z) A J B ≤ cmi (S (Z ∪ E)) A J B + info S Z E (B ∪ J) := by
  have hm := h.gain_mono hZ hE subset_union_left (union_subset (union_subset hA hJ) hB)
  have ht := h.gain_le hZ hE (union_subset hB hJ)
  unfold cmi
  rw [union_comm J B]
  linarith only [hm,ht,h.gain_nonneg hZ hE hJ]

/-- The entropy cut estimate pays twice for the remaining exterior. -/
theorem conditional_through (hZ : Z ⊆ U) (hE : E ⊆ U \ Z)
    (hA : A ⊆ U \ (Z ∪ E)) (hB : B ⊆ U \ (Z ∪ E)) (hJ : J ⊆ U \ (Z ∪ E))
    (hd : Disjoint A (B ∪ J)) :
    cmi (S Z) (A ∪ E) J B ≤ cmi (S (Z ∪ E)) A J B +
      2 * info S Z E ((U \ (Z ∪ E)) \ A) := by
  rw [cmi_eq_info, cmi_eq_info]
  rw [union_comm] at hd
  linarith only [h.cut hZ hE hA (union_subset hJ hB) hd, h.local_record hZ hE hA hJ]

/-- Give the complete local record back to the first quantum wing.
The two surviving terms are differences of monotone measurement gains. -/
theorem conditional_restore (hZ : Z ⊆ U) (hE : E ⊆ U \ Z)
    (hA : A ⊆ U \ (Z ∪ E)) (hB : B ⊆ U \ (Z ∪ E)) (hJ : J ⊆ U \ (Z ∪ E)) :
    cmi (S (Z ∪ E)) A J B ≤ cmi (S Z) (A ∪ E) J B := by
  rw [cmi_eq_info, cmi_eq_info]
  have hi : (U \ (Z ∪ E)) \ (A ∪ (J ∪ B)) ⊆ (U \ (Z ∪ E)) \ (A ∪ J) := by grind
  have hn : (U \ (Z ∪ E)) \ (A ∪ J) ⊆ U \ (Z ∪ E) := sdiff_subset
  linarith only [h.cut_identity hZ hE hA (union_subset hJ hB),h.cut_identity hZ hE hA hJ,
    h.gain_mono hZ hE subset_union_left (union_subset hJ hB), h.gain_mono hZ hE hi hn]

/-- Discard the first wing's remote part by a single ordinary
information measurement against the rest. -/
theorem conditional_trim (hZ : Z ⊆ U) (hd : Disjoint E (A ∪ B ∪ J)) :
    cmi (S Z) (A ∪ E) J B ≤ cmi (S Z) A J B + info S Z E (A ∪ B ∪ J) := by
  have hm := h.submodular _ hZ
  have hdis : Disjoint E (J ∪ A) := hd.mono_right (by grind)
  have he := hm.cmi_le_chain (A := E) (B := ∅) (C := J ∪ A) (D := B)
    (by grind [Finset.disjoint_left])
  rw [empty_union, show J ∪ A ∪ B = A ∪ B ∪ J by ac_rfl] at he
  rw [cmi_symm _ (A ∪ E), cmi_chain, cmi_symm _ B J A, cmi_symm _ B (J ∪ A)]
  exact add_le_add le_rfl he

end Law
end UniqueCFT.Entropy.Partition
