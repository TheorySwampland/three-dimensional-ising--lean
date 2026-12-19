module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Basic
import Mathlib.Tactic.Ring

/-! The transposition between a distinguished index and a word slot
preserves counting measure. Applying it to the diagonal contraction gives
the exact sum of squares behind the trace term. -/

@[expose] public section
namespace StressTensor.IsingIII.EvenCurrent.Linear

open StressTensor.IsingIII.RadialSpin.Odd
open Function (update)

variable {m : ℕ}

/-- Exchange the leading index with the chosen slot of a word. -/
theorem swap_sum (k : Fin m) (F : Fin 3 → Rank.Index m → ℝ) :
    (∑ b : Fin 3, ∑ v : Rank.Index m, F (v k) (update v k b)) = ∑ b, ∑ v, F b v := by
  let e (x : Fin 3 × Rank.Index m) : Fin 3 × Rank.Index m :=
    (x.2 k, update x.2 k x.1)
  have he : Function.Involutive e := by
    rintro ⟨b, v⟩
    simp only [e, Function.update_self, Function.update_idem, Function.update_eq_self]
  have h := Equiv.sum_comp (he.toPerm e) (fun x => F x.1 x.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  exact h

/-- Pairing the contraction with the original tensor gives a square.
Summing over all words counts each contracted word three times. -/
theorem trace_square (L : Fin 3 → Rank.Index m → ℝ) (k : Fin m) :
    3 * (∑ b : Fin 3, ∑ v : Rank.Index m, L b v *
      (if v k = b then ∑ a : Fin 3, L a (update v k a) else 0)) =
      ∑ v : Rank.Index m, (∑ a : Fin 3, L a (update v k a)) ^ 2 := by
  let T (v : Rank.Index m) := ∑ a : Fin 3, L a (update v k a)
  have ht (v : Rank.Index m) (b : Fin 3) : T (update v k b) = T v := by
    simp only [T, Function.update_idem]
  have hs := swap_sum k (fun _ v => L (v k) v * T v)
  simp only [Function.update_self, ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at hs
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_zero, Fintype.sum_ite_eq]
  change 3 * (∑ v : Rank.Index m, L (v k) v * T v) = _
  rw [← hs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_mul, sq]

/-- Pairing the difference from a transposition gives half the squared
distance from the transposed array. -/
theorem swap_square (L : Fin 3 → Rank.Index m → ℝ) (k : Fin m) :
    2 * (∑ b : Fin 3, ∑ v : Rank.Index m, L b v * (L b v - L (v k) (update v k b))) =
      ∑ b : Fin 3, ∑ v : Rank.Index m, (L b v - L (v k) (update v k b)) ^ 2 := by
  have hs := swap_sum k (fun b v => L b v * (L b v - L (v k) (update v k b)))
  simp only [Function.update_self, Function.update_idem, Function.update_eq_self] at hs
  rw [two_mul]
  calc
    _ = (∑ b : Fin 3, ∑ v : Rank.Index m, L b v * (L b v - L (v k) (update v k b))) +
        ∑ b : Fin 3, ∑ v : Rank.Index m,
          L (v k) (update v k b) * (L (v k) (update v k b) - L b v) := by rw [hs]
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring

end StressTensor.IsingIII.EvenCurrent.Linear
