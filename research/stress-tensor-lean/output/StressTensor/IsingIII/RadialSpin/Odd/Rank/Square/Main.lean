module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Square.Pair
import Mathlib.Tactic.Ring

/-! The Cartesian Casimir of an arbitrary tensor is a sum over
ordered pairs of slots. Vanishing traces leave only the transpositions,
so a symmetric trace-free tensor has eigenvalue n(n+1). -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open StressTensor.Unitarity
open Function (update)

variable {E : Type*} [NormedAddCommGroup E] {n : ℕ} {T : Index n → E}

namespace Square

private theorem slot_sum (i j a : Fin 3) (V : Fin 3 → Fin n → E) :
    slot i j a (fun b => ∑ l, V b l) = ∑ l, slot i j a (fun b => V b l) := by
  by_cases hi : a = i
  · simp only [slot, ite_eq_left hi]
  by_cases hj : a = j
  · simp only [slot, ite_eq_right hi, ite_eq_left hj, Finset.sum_neg_distrib]
  simp only [slot, ite_eq_right hi, ite_eq_right hj, Finset.sum_const_zero]

theorem action_twice (i j : Fin 3) (T : Index n → E) (v : Index n) :
    action i j (action i j T) v = ∑ k, ∑ l, twice i j T v k l := by
  unfold action twice
  exact Finset.sum_congr rfl fun k _ => slot_sum i j (v k)
    (fun a l => slot i j (update v k a l) (fun b => T (update (update v k a) l b)))

theorem casimir_sum (T : Index n → E) (v : Index n) :
    casimir T v = ∑ k, ∑ l, entry T v k l := by
  simp only [casimir, action_twice, entry, Finset.sum_sub_distrib, Finset.sum_neg_distrib]

end Square

theorem casimir_expand (T : Index n → E) (v : Index n) :
    casimir T v = (2*n : ℕ) • T v +
      ∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, (T (v ∘ Equiv.swap k l) -
        (if v k = v l then ∑ a : Fin 3, T (update (update v k a) l a) else 0)) := by
  have he : (2*n : ℕ) • T v = ∑ _ : Fin n, (2 : ℕ) • T v := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_smul, Nat.mul_comm n]
  rw [Square.casimir_sum, he, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Square.entry_self]
  exact congrArg ((2 : ℕ) • T v + ·) (Finset.sum_congr rfl fun l hl =>
    Square.entry_ne T v (Finset.ne_of_mem_erase hl).symm)

theorem casimir_tracefree (ht : Tracefree T) (v : Index n) :
    casimir T v = (2*n : ℕ) • T v +
      ∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, T (v ∘ Equiv.swap k l) := by
  rw [casimir_expand]
  refine congrArg ((2*n : ℕ) • T v + ·) (Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l hl => ?_)
  simp [ht v k l (Finset.ne_of_mem_erase hl).symm]

theorem casimir_symmetric_nsmul (hs : Symmetric T) (ht : Tracefree T) (v : Index n) :
    casimir T v = (n*(n+1) : ℕ) • T v := by
  have he : 2*n + n*(n-1) = n*(n+1) := by
    cases n with
    | zero => rfl
    | succ m => rw [Nat.succ_sub_one]; ring
  rw [casimir_tracefree ht]
  simp only [hs v, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, smul_smul, ← add_smul, he]

theorem casimir_symmetric [InnerProductSpace ℝ E] (hs : Symmetric T) (ht : Tracefree T)
    (v : Index n) : casimir T v = ((n : ℝ) * (n+1)) • T v := by
  rw [casimir_symmetric_nsmul hs ht, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]

end StressTensor.IsingIII.RadialSpin.Odd.Rank
