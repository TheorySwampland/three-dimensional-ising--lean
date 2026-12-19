module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Square.Pair
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-! Hold the first slot fixed in the Cartesian Casimir expansion.
It contributes two against itself and one against each remaining
slot of a symmetric trace-free tensor. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open Square StressTensor.Unitarity StressTensor.Unitarity.Angular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {T : Index (n+1) → E}

private theorem first_sum (hs : Symmetric T) (ht : Tracefree T) (v : Index (n+1)) :
    (∑ l, entry T v 0 l) = ((n : ℝ) + 2) • T v := by
  have he (l : Fin n) : entry T v 0 l.succ = T v := by
    have h := (Fin.succ_ne_zero l).symm
    rw [entry_ne T v h, hs v, ht v 0 l.succ h, ite_self, sub_zero]
  rw [Fin.sum_univ_succ, entry_self]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, add_smul,
    Nat.cast_smul_eq_nsmul, two_smul, add_comm]

private theorem first_action (hs : Symmetric T) (ht : Tracefree T) (w : Index n)
    (a : Fin 3) :
    -slot 0 1 a (fun b => action 0 1 T (Fin.cons b w)) -
      slot 0 2 a (fun b => action 0 2 T (Fin.cons b w)) -
      slot 1 2 a (fun b => action 1 2 T (Fin.cons b w)) =
      ((n : ℝ) + 2) • T (Fin.cons a w) := by
  rw [← first_sum hs ht]
  fin_cases a <;>
    simp [entry, twice, action, slot, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]

/-- Every choice of tail indices gives a null row at the energy
equal to the tensor rank plus one. -/
theorem Acts.row_null {A : Angular E} (ha : Acts A T) (hs : Symmetric T) (ht : Tracefree T)
    (w : Index n) :
    let v : Row E := (T (Fin.cons 0 w), T (Fin.cons 1 w), T (Fin.cons 2 w))
    ((n : ℝ) + 2) * pair v v + pair v (A.L v) = 0 := by
  intro v
  have h₀ := first_action hs ht w 0
  have h₁ := first_action hs ht w 1
  have h₂ := first_action hs ht w 2
  simp [slot] at h₀ h₁ h₂
  have he : A.L v + ((n : ℝ) + 2) • v = 0 := by
    unfold v
    ext <;> simp only [Angular.L_apply, ha.x, ha.y, ha.z, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, ← h₀, ← h₁, ← h₂] <;> abel
  rw [add_comm, ← pair_smul_right, ← pair_add_right, he]
  simp [pair]

end StressTensor.IsingIII.RadialSpin.Odd.Rank
