module

public import UniqueCFT.Entropy.Inner.Rectangle.Clip
import Mathlib.Tactic.Linarith

/-! Removing a part of the condition costs only its information with
the opposite exterior. Purity is invoked before adjoining the rest of
the common region to the two wings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle

open Finset Partition

variable {ι : Type*} [DecidableEq ι] {U : Finset ι}
    {S : Finset ι → Finset ι → ℝ} {e : ℝ}

theorem opening (h : Law U S) {P Q J H : Finset ι}
    (hp : P ⊆ U) (hq : Q ⊆ U) (hj : J ⊆ U) (hh : H ⊆ J)
    (hpq : Disjoint P Q) (hpj : Disjoint P J) (hqj : Disjoint Q J)
    (hb : Budget U S H (U \ (P ∪ J)) e) :
    cmi (S ∅) P J Q ≤ cmi (S ∅) P (J \ H) Q + e := by
  let D := J \ H
  let L := D ∪ P
  let W := U \ (H ∪ L ∪ Q)
  have hs := h.submodular ∅ (empty_subset _)
  have hu : PureOn (S ∅) U := by simpa using h.pure ∅ (empty_subset _)
  have h₁ : Disjoint H L := by unfold L D; grind [Finset.disjoint_left]
  have h₂ : Disjoint H Q := by grind [Finset.disjoint_left]
  have h₃ : Disjoint L Q := by unfold L D; grind [Finset.disjoint_left]
  have h₄ : H ∪ L ∪ Q ∪ W = U := by
    unfold W L D
    ext
    grind
  have h₅ : Disjoint (H ∪ L ∪ Q) W := disjoint_sdiff_self_right
  have h₆ : Disjoint H W := h₅.mono_left (subset_union_left.trans subset_union_left)
  have h₇ : Disjoint L W := h₅.mono_left (subset_union_right.trans subset_union_left)
  have h₈ : Disjoint Q W := h₅.mono_left subset_union_right
  have hdual := hu.cmi_dual h₁ h₂ h₆ h₃ h₇ h₈ h₄
  have hsmall : cmi (S ∅) H L Q ≤ e := by
    have hsub : W ∪ Q ⊆ U \ (P ∪ J) := by
      unfold W L D
      grind [Finset.disjoint_left]
    have hcost : cmi (S ∅) H ∅ (U \ (P ∪ J)) ≤ e := by
      simpa only [info,sdiff_empty] using hb.bound ∅ (empty_subset _)
    have hl : cmi (S ∅) H W Q ≤ cmi (S ∅) H ∅ (W ∪ Q) := by
      rw [cmi_chain,empty_union]
      exact le_add_of_nonneg_left (hs.cmi_nonneg_of_disjoint h₆)
    rw [hdual]
    exact hl.trans ((hs.cmi_mono (Subset.refl H) hsub hb.disjoint).trans hcost)
  have hh' : cmi (S ∅) Q J P ≤ cmi (S ∅) Q D (H ∪ P) := by
    have hc := hs.cmi_le_chain (A := Q) (B := D) (C := H) (D := P)
      (by grind [Finset.disjoint_left])
    rwa [show D ∪ H = J from sdiff_union_of_subset hh] at hc
  rw [cmi_symm (S ∅) P J Q]
  refine hh'.trans ?_
  rw [union_comm H P,cmi_chain,cmi_symm (S ∅) Q D P,cmi_symm (S ∅) Q (D ∪ P) H]
  exact add_le_add le_rfl hsmall

end UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
end
