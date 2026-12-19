module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Action
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-! The Cartesian infinitesimal rotations on two tensor slots.
A repeated slot contributes twice the original entry. Distinct
slots give a transposition minus the corresponding contraction. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank.Square

open StressTensor.Unitarity
open Function (update)

variable {E : Type*} [NormedAddCommGroup E] {n : ℕ}

private theorem diagonal (a : Fin 3) (V : Fin 3 → E) :
    -slot 0 1 a (fun b => slot 0 1 b V) - slot 0 2 a (fun b => slot 0 2 b V) -
      slot 1 2 a (fun b => slot 1 2 b V) = (2 : ℕ) • V a := by
  fin_cases a <;> simp [slot, two_nsmul]

private theorem distinct (a b : Fin 3) (W : Fin 3 → Fin 3 → E) :
    -slot 0 1 a (fun r => slot 0 1 b (W r)) - slot 0 2 a (fun r => slot 0 2 b (W r)) -
      slot 1 2 a (fun r => slot 1 2 b (W r)) =
      W b a - (if a = b then ∑ r, W r r else 0) := by
  fin_cases a <;> fin_cases b <;> simp [slot, Fin.sum_univ_three] <;> abel

private theorem swap (v : Index n) {k l : Fin n} (h : k ≠ l) :
    update (update v k (v l)) l (v k) = v ∘ Equiv.swap k l := by
  funext a
  rw [Function.comp_apply]
  by_cases hk : a = k
  · subst a
    rw [Function.update_of_ne h, Function.update_self, Equiv.swap_apply_left]
  by_cases hl : a = l
  · subst a
    rw [Function.update_self, Equiv.swap_apply_right]
  rw [Function.update_of_ne hl, Function.update_of_ne hk, Equiv.swap_apply_of_ne_of_ne hk hl]

/-- The ordered pair of slots selected in a twice-applied plane rotation. -/
def twice (i j : Fin 3) (T : Index n → E) (v : Index n) (k l : Fin n) : E :=
  slot i j (v k) (fun a =>
    slot i j (update v k a l) (fun b => T (update (update v k a) l b)))

def entry (T : Index n → E) (v : Index n) (k l : Fin n) : E :=
  -twice 0 1 T v k l - twice 0 2 T v k l - twice 1 2 T v k l

theorem entry_self (T : Index n → E) (v : Index n) (k : Fin n) :
    entry T v k k = (2 : ℕ) • T v := by
  unfold entry twice
  simp only [Function.update_self, Function.update_idem]
  simpa only [Function.update_eq_self] using diagonal (v k) (fun b => T (update v k b))

theorem entry_ne (T : Index n → E) (v : Index n) {k l : Fin n} (h : k ≠ l) :
    entry T v k l = T (v ∘ Equiv.swap k l) -
      (if v k = v l then ∑ a : Fin 3, T (update (update v k a) l a) else 0) := by
  unfold entry twice
  simp only [Function.update_of_ne h.symm]
  simpa only [swap v h] using distinct (v k) (v l)
    (fun a b => T (update (update v k a) l b))

end StressTensor.IsingIII.RadialSpin.Odd.Rank.Square
end
