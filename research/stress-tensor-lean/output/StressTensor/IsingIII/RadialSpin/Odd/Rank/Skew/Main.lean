module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Skew.Permute
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Square.Main
import Mathlib.Tactic.Ring

/-! On the difference of two choices of the first slot, the common
part of the sum over all ordered transpositions cancels. The remaining
eigenvalue is that of a tensor of rank one less. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

variable {E : Type*} {n : ℕ}

/-- Each distinguished slot is moved to every other slot twice. -/
theorem sum_swap_slot [AddCommMonoid E] (p : Fin (n+2) → E) (i : Fin (n+2)) :
    (∑ k, ∑ l, p (Equiv.swap k l i)) = (2 : ℕ) • (∑ k, p k) + (n*(n+2)) • p i := by
  have hc : (Finset.univ.erase i).card = n+1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rfl
  have hr (k : Fin (n+2)) (hk : k ∈ Finset.univ.erase i) :
      (∑ l, p (Equiv.swap k l i)) = p k + (n+1) • p i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Equiv.swap_apply_right]
    have he : (∑ l ∈ Finset.univ.erase i, p (Equiv.swap k l i)) =
        ∑ _ ∈ Finset.univ.erase i, p i :=
      Finset.sum_congr rfl fun l hl => congrArg p (Equiv.swap_apply_of_ne_of_ne
        (Finset.ne_of_mem_erase hk).symm (Finset.ne_of_mem_erase hl).symm)
    rw [he, Finset.sum_const, hc]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_congr rfl hr,
    Finset.sum_add_distrib, Finset.sum_const, hc, smul_smul, show (n+1)*(n+1) = 1+n*(n+2) by ring,
    add_smul, one_smul, ← add_assoc (∑ k ∈ Finset.univ.erase i, p k),
    add_comm _ (p i), Finset.add_sum_erase _ _ (Finset.mem_univ i), two_nsmul, add_assoc]
  simp only [Equiv.swap_apply_left]

variable [NormedAddCommGroup E] {L : Index (n+2) → E}

/-- Include the diagonal transpositions in the double sum. -/
theorem casimir_tracefree_all {T : Index n → E} (ht : Tracefree T) (v : Index n) :
    casimir T v = n • T v + ∑ k, ∑ l, T (v ∘ Equiv.swap k l) := by
  have he (k : Fin n) : (∑ l, T (v ∘ Equiv.swap k l)) =
      T v + ∑ l ∈ Finset.univ.erase k, T (v ∘ Equiv.swap k l) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Equiv.swap_self]
    rfl
  simp_rw [he]
  rw [casimir_tracefree ht, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← add_assoc, ← add_smul, two_mul]

theorem casimir_skew_nsmul (hs : lowerSymmetric L) (ht : Tracefree L) (v : Index (n+2)) :
    casimir (skew L) v = ((n+1)*(n+2) : ℕ) • skew L v := by
  let p (i : Fin (n+2)) := L (v ∘ Equiv.swap 0 i)
  have hp : p 0 - p 1 = skew L v := by simp [p, skew]
  have he (k l : Fin (n+2)) : skew L (v ∘ Equiv.swap k l) =
      p (Equiv.swap k l 0) - p (Equiv.swap k l 1) := hs.skew_permute v _
  rw [casimir_tracefree_all ht.skew]
  simp only [he, Finset.sum_sub_distrib]
  rw [sum_swap_slot p 0, sum_swap_slot p 1, add_sub_add_left_eq_sub, ← smul_sub, hp, ← add_smul,
    show n+2+n*(n+2) = (n+1)*(n+2) by ring]

theorem casimir_skew {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {L : Index (n+2) → E} (hs : lowerSymmetric L) (ht : Tracefree L)
    (v : Index (n+2)) : casimir (skew L) v = (((n : ℝ)+1)*(n+2)) • skew L v := by
  rw [casimir_skew_nsmul hs ht, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]

end StressTensor.IsingIII.RadialSpin.Odd.Rank
