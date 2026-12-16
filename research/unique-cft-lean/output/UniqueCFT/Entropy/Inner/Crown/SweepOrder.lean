module

public import UniqueCFT.Entropy.Inner.Ordered
import Mathlib.Data.Finset.Max

/-! A sparse chain rule. Selected sites need distinct entrance times
only among themselves. The omitted sites in each history are arbitrary,
provided the histories are nested and contain earlier selections. -/

@[expose] public section
namespace UniqueCFT.Entropy.Sweep.Inner.Crown

open Finset

variable {ι : Type*} [DecidableEq ι] {S : Finset ι → ℝ}
  {A B U V : Finset ι} {clock : ι → ℝ} {H : ι → Finset ι}

theorem sparse_chain (hs : Submodular S) (hd : Disjoint U V)
    (hi : Set.InjOn clock A) (hu : ∀ i ∈ A, insert i (H i) ⊆ U)
    (hh : ∀ i ∈ A, ∀ j ∈ A, clock i < clock j → insert i (H i) ⊆ H j) :
    (∑ i ∈ A, siteGain S V (B ∪ H i) i) ≤ cmi S U B V := by
  induction A using Finset.strongInductionOn generalizing U with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hA
    · rw [sum_empty]
      exact hs.cmi_nonneg_of_disjoint hd
    obtain ⟨j,hj,hmax⟩ := A.exists_max_image clock hA
    have hd' : Disjoint (insert j (H j)) V := hd.mono_left (hu j hj)
    have hd'' : Disjoint (H j) V := hd'.mono_left (subset_insert _ _)
    have hs' := erase_subset j A
    have hu' (i : ι) (hi' : i ∈ A.erase j) : insert i (H i) ⊆ H j := by
      obtain ⟨hne,hij⟩ := mem_erase.mp hi'
      exact hh _ hij _ hj ((hmax _ hij).lt_of_ne (fun he => hne (hi hij hj he)))
    have hprev := ih _ (erase_ssubset hj) hd'' (hi.mono hs') hu'
      (fun i hi' k hk => hh i (hs' hi') k (hs' hk))
    rw [← sum_erase_add _ _ hj]
    refine (add_le_add_left hprev _).trans ?_
    refine le_trans ?_ (hs.cmi_mono (B := B) (hu j hj) (Subset.refl _) hd)
    rw [cmi_symm S (insert _ _),← union_singleton,cmi_chain,cmi_symm S V B,
      cmi_symm S V (B ∪ _)]
    exact le_rfl

end UniqueCFT.Entropy.Sweep.Inner.Crown
