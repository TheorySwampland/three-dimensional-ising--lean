module

public import UniqueCFT.Entropy.Inner.Far.Weak
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A sparse two-sided chain with an arbitrary nested history.
The reversed history includes the root before it is erased. -/

@[expose] public section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open Finset

variable {ι : Type*} [DecidableEq ι] {S F : Finset ι → ℝ}
    {U B D A V : Finset ι} {clock : ι → ℝ} {H : ι → Finset ι}

private theorem ordered_transfer (hm : ∀ ⦃P Q⦄, P ⊆ Q → Q ⊆ U → F P ≤ F Q)
    (hi : Set.InjOn clock A) (hv : V ⊆ U) (hu : ∀ i ∈ A, insert i (H i) ⊆ V)
    (hh : ∀ i ∈ A, ∀ j ∈ A, clock i < clock j → insert i (H i) ⊆ H j) :
    (∑ i ∈ A, increment F i (H i)) ≤ F V - F ∅ := by
  induction A using Finset.strongInductionOn generalizing V with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|hA
    · rw [sum_empty]
      exact sub_nonneg.mpr (hm (empty_subset _) hv)
    obtain ⟨j,hj,hmax⟩ := A.exists_max_image clock hA
    have he := erase_subset j A
    have hs (i) (h' : i ∈ A.erase j) := hh i (he h') j hj
      ((hmax i (he h')).lt_of_ne (fun e => (mem_erase.mp h').1 (hi (he h') hj e)))
    have hh₁ := ih _ (erase_ssubset hj) (hi.mono he)
      ((subset_insert _ _).trans ((hu j hj).trans hv)) hs
      (fun i hi' k hk => hh i (he hi') k (he hk))
    rw [← sum_erase_add _ _ hj, increment]
    linarith only [hh₁,hm (hu j hj) hv]

def exchange (S : Finset ι → ℝ) (U B D : Finset ι) (i : ι) (H : Finset ι) :=
  increment S i ((B ∪ H).erase i) + increment S i ((D ∪ (U \ H)).erase i)

theorem exchange_eq (S : Finset ι → ℝ) {i : ι} {W : Finset ι}
    (hu : i ∈ U) (hb : i ∉ B) (hd : i ∉ D) (hw : i ∉ W) :
    exchange S U B D i W = increment (transfer S U B D) i W := by
  have he : (D ∪ (U \ W)).erase i = D ∪ (U \ insert i W) := by
    ext k
    have hh : k = i → k ∉ D := fun h => h.symm ▸ hd
    simp only [mem_erase,mem_union,mem_sdiff,mem_insert]
    tauto
  have hx : insert i (D ∪ (U \ insert i W)) = D ∪ (U \ W) := by
    rw [← he,insert_erase (mem_union_right _ (mem_sdiff.mpr ⟨hu,hw⟩))]
  rw [exchange,erase_eq_of_notMem (show i ∉ B ∪ W from fun e =>
    (mem_union.mp e).elim hb hw),he]
  simp only [increment,transfer,hx,union_insert]
  ring

theorem sparse_exchange (h : Submodular S) (he : ExteriorDecay S)
    (hB : Disjoint B D) (hU : Disjoint U D) (hUB : Disjoint U B)
    (hi : Set.InjOn clock A)
    (hu : ∀ i ∈ A, insert i (H i) ⊆ U) (hn : ∀ i ∈ A, i ∉ H i)
    (hh : ∀ i ∈ A, ∀ j ∈ A, clock i < clock j → insert i (H i) ⊆ H j) :
    (∑ i ∈ A, exchange S U B D i (H i)) ≤
      S (B ∪ U) + S (D ∪ U) - S B - S D := by
  have ht := ordered_transfer (F := transfer S U B D) (fun _ _ =>
    transfer_mono h he hB hU hUB) hi (Subset.refl _) hu hh
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (ht.trans_eq ?_)
  · intro i hit
    have hi' := hu i hit (mem_insert_self i _)
    exact exchange_eq S hi' (disjoint_left.mp hUB hi') (disjoint_left.mp hU hi') (hn i hit)
  · simp only [transfer,Finset.sdiff_self,sdiff_empty,union_empty]
    ring

end UniqueCFT.Entropy.Sweep.Inner.Far
