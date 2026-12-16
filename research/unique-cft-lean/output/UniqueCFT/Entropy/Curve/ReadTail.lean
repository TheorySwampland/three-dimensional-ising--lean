module

public import UniqueCFT.Entropy.Partition.Measurement
import Mathlib.Tactic.Linarith

/-! Exact unmeasured complement for a further local record. The
error upon truncating its exterior is bounded by the *unconditional*
information between the whole inner region and the discarded tail. -/

@[expose] public section
namespace UniqueCFT.Entropy.Partition

open Finset

variable {ι : Type*} [DecidableEq ι] {S : Finset ι → Finset ι → ℝ}
  {U K P T X : Finset ι}

theorem Law.read_tail (h : Law U S) (hp : Disjoint P (T ∪ X)) (ht : Disjoint T X)
    (hb : P ∪ T ∪ X ⊆ K) (hk : K ⊆ U) :
    S P (X ∪ T) - S (P ∪ T) X -
      (S P (K \ (P ∪ T ∪ X)) - S (P ∪ T) (K \ (P ∪ T ∪ X))) ∈
      Set.Icc 0 (S ∅ (P ∪ T ∪ X) + S ∅ K - S ∅ (K \ (P ∪ T ∪ X))) := by
  let B := P ∪ T ∪ X
  let W := U \ K
  let Y := K \ B
  let A := U \ B
  have hP : P ⊆ U := (subset_union_left.trans subset_union_left).trans (hb.trans hk)
  have hT : T ⊆ U \ P := by grind [Finset.disjoint_left]
  have hPT : P ∪ T ⊆ U := subset_union_left.trans (hb.trans hk)
  have hE := empty_subset U
  have hD := h.pure ∅ hE
  rw [sdiff_empty] at hD
  have h₁ : S P (X ∪ T) = S P A :=
    h.pure _ hP _ _ (by grind [Finset.disjoint_left]) (by ext i; grind [Finset.disjoint_left])
  have h₂ : S (P ∪ T) X = S (P ∪ T) A :=
    h.pure _ hPT _ _ (by grind [Finset.disjoint_left]) (by ext i; grind [Finset.disjoint_left])
  have h₃ : S P Y = S P (X ∪ T ∪ W) :=
    h.pure _ hP _ _ (by grind [Finset.disjoint_left]) (by ext i; grind [Finset.disjoint_left])
  have h₄ : S (P ∪ T) Y = S (P ∪ T) (X ∪ W) :=
    h.pure _ hPT _ _ (by grind [Finset.disjoint_left]) (by ext i; grind [Finset.disjoint_left])
  have h₅ : S ∅ K = S ∅ W := hD _ _ disjoint_sdiff_self_right (union_sdiff_of_subset hk)
  have h₆ : S ∅ Y = S ∅ (B ∪ W) :=
    hD _ _ (by grind [Finset.disjoint_left]) (by ext i; grind)
  change S P (X ∪ T) - S (P ∪ T) X - (S P Y - S (P ∪ T) Y) ∈
    Set.Icc 0 (S ∅ B + S ∅ K - S ∅ Y)
  constructor
  · rw [h₁,h₂]
    exact sub_nonneg.mpr (h.gain_mono hP hT (sdiff_subset_sdiff_left B hk) (by grind))
  rw [h₃,h₄,h₅,h₆]
  have hi := h.local_record hE (E := P) (by simpa using hP)
    (A := X ∪ T) (B := W) (by grind [Finset.disjoint_left]) (by grind)
  rw [empty_union,show X ∪ T ∪ P = B by unfold B; ac_rfl,
    h.info_eq hP,h.info_eq hE] at hi
  have h₇ := h.gain_nonneg hP hT (A := W) (by grind)
  have h₈ : 0 ≤ info S (P ∪ T) X W :=
    (h.submodular _ hPT).cmi_nonneg_of_disjoint (by grind [Finset.disjoint_left])
  rw [h.info_eq hPT] at h₈
  linarith only [hi,h₇,h₈]

end UniqueCFT.Entropy.Partition
end
