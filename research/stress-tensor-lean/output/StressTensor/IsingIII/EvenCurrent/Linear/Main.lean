module

public import StressTensor.IsingIII.EvenCurrent.Linear.Square
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Equality in the finite tensor identity forces every leading-slot
transposition to act trivially and every leading-slot trace to vanish. -/

@[expose] public section
namespace StressTensor.IsingIII.EvenCurrent

open StressTensor.IsingIII.RadialSpin.Odd
open Function (update)

variable {m : ℕ} (L : Fin 3 → Rank.Index m → ℝ)
    (h : ∀ b v, (m : ℝ) * L b v = ∑ k : Fin m,
      (L (v k) (update v k b) - if v k = b then ∑ a : Fin 3, L a (update v k a) else 0))

include h

private theorem zero_squares (k : Fin m) :
    (∑ b : Fin 3, ∑ v : Rank.Index m, (L b v - L (v k) (update v k b)) ^ 2) = 0 ∧
    (∑ v : Rank.Index m, (∑ a : Fin 3, L a (update v k a)) ^ 2) = 0 := by
  let D (j : Fin m) (b : Fin 3) (v : Rank.Index m) :=
    L b v * (L b v - (L (v j) (update v j b) -
      if v j = b then ∑ a : Fin 3, L a (update v j a) else 0))
  let S (j : Fin m) := ∑ b : Fin 3, ∑ v : Rank.Index m, D j b v
  let A (j : Fin m) := ∑ b : Fin 3, ∑ v : Rank.Index m, (L b v - L (v j) (update v j b)) ^ 2
  let T (j : Fin m) := ∑ v : Rank.Index m, (∑ a : Fin 3, L a (update v j a)) ^ 2
  have total : ∑ j, S j = 0 := by
    unfold S
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun v _ => ?_
    unfold D
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← h b v, sub_self, mul_zero]
  have decomp (j : Fin m) : 6 * S j = 3 * A j + 2 * T j := by
    have he (x y t : ℝ) : x * (x - (y - t)) = x * (x - y) + x * t := by ring
    simp only [S, D, he, Finset.sum_add_distrib, A, T]
    rw [← Linear.swap_square, ← Linear.trace_square]
    ring
  have hA (j : Fin m) : 0 ≤ A j :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hT (j : Fin m) : 0 ≤ T j := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS (j : Fin m) : 0 ≤ S j := by linarith only [decomp j, hA j, hT j]
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hS j)).mp total k (Finset.mem_univ _)
  change A k = 0 ∧ T k = 0
  constructor <;> linarith only [hk, decomp k, hA k, hT k]

/-- The leading index can be exchanged with any word slot. -/
theorem linear_symmetric : ∀ b v k, L b v = L (v k) (update v k b) := by
  intro b v k
  have hb := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp
      (zero_squares L h k).1 b (Finset.mem_univ _)
  have hv := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
    hb v (Finset.mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hv)

/-- The same identity also eliminates the trace involving the leading index. -/
theorem linear_tracefree : ∀ v k, (∑ a : Fin 3, L a (update v k a)) = 0 := by
  intro v k
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
    (zero_squares L h k).2 v (Finset.mem_univ _))

end StressTensor.IsingIII.EvenCurrent
