module

public import UniqueCFT.Entropy.Inner.Rectangle.Pin.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Splitting two disjoint groups costs only one copy of their mutual
information. The information between the two conditioning sets is
absorbed by the information between the two enlarged first wings. -/

@[expose] public section
namespace UniqueCFT.Entropy.Partition

open Finset

variable {ι : Type*} [DecidableEq ι] {S : Finset ι → Finset ι → ℝ}
    {U Z : Finset ι} {e : ℝ}

theorem conditional_group_identity (S : Finset ι → Finset ι → ℝ)
    (Z A B J C D K : Finset ι) :
    cmi (S Z) (A ∪ C) (J ∪ K) (B ∪ D) =
      cmi (S Z) A J B + cmi (S Z) C K D +
        info S Z (A ∪ J ∪ B) (C ∪ K ∪ D) + info S Z J K -
        info S Z (A ∪ J) (C ∪ K) - info S Z (J ∪ B) (K ∪ D) := by
  simp only [info,cmi,union_empty,empty_union]
  rw [show A ∪ C ∪ (J ∪ K) ∪ (B ∪ D) = A ∪ J ∪ B ∪ (C ∪ K ∪ D) by ac_rfl,
    show A ∪ C ∪ (J ∪ K) = A ∪ J ∪ (C ∪ K) by ac_rfl,
    show J ∪ K ∪ (B ∪ D) = J ∪ B ∪ (K ∪ D) by ac_rfl]
  ring

namespace Law

variable (h : Law U S)
include h

theorem conditional_split_at (hZ : Z ⊆ U) (A B J C D K : Finset ι)
    (hd : Disjoint (A ∪ J ∪ B) (C ∪ K ∪ D)) :
    cmi (S Z) (A ∪ C) (J ∪ K) (B ∪ D) ≤ cmi (S Z) A J B + cmi (S Z) C K D +
      info S Z (A ∪ J ∪ B) (C ∪ K ∪ D) := by
  rw [conditional_group_identity]
  have h₁ := h.mono hZ (show J ⊆ A ∪ J from subset_union_right)
    (show K ⊆ C ∪ K from subset_union_right) (hd.mono subset_union_left subset_union_left)
  have h₂ : 0 ≤ info S Z (J ∪ B) (K ∪ D) :=
    (h.submodular _ hZ).cmi_nonneg_of_disjoint (hd.mono (by grind) (by grind))
  linarith only [h₁,h₂]

theorem conditional_split_sharp (A B J C D K : Finset ι)
    (hb : Budget U S (A ∪ J ∪ B) (C ∪ K ∪ D) e) :
    cmi (S ∅) (A ∪ C) (J ∪ K) (B ∪ D) ≤ cmi (S ∅) A J B + cmi (S ∅) C K D + e := by
  have he := hb.bound ∅ (empty_subset _)
  rw [sdiff_empty,sdiff_empty] at he
  exact (h.conditional_split_at (empty_subset _) _ _ _ _ _ _ hb.disjoint).trans
    (add_le_add le_rfl he)

theorem conditional_split (A B J C D K : Finset ι)
    (hb : Budget U S (A ∪ J ∪ B) (C ∪ K ∪ D) e) :
    cmi (S ∅) (A ∪ C) (J ∪ K) (B ∪ D) ≤ cmi (S ∅) A J B + cmi (S ∅) C K D + 2 * e := by
  have he := hb.bound ∅ (empty_subset _)
  rw [sdiff_empty,sdiff_empty] at he
  have hn : 0 ≤ e := ((h.submodular _ (empty_subset _)).cmi_nonneg_of_disjoint hb.disjoint).trans he
  exact (h.conditional_split_sharp A B J C D K hb).trans
    (add_le_add le_rfl (by linarith only [hn]))

end Law
end UniqueCFT.Entropy.Partition
