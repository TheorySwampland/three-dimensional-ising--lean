module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Bracket.Map
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Turn.Cons
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! The bracket on tensor indices has the reversed composition order.
Splitting off the leading slot cancels both mixed terms. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open StressTensor.Unitarity

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

private theorem slot_add (i j a : Fin 3) (F G : Fin 3 → E) :
    slot i j a (fun b => F b + G b) = slot i j a F + slot i j a G := by
  unfold slot
  split_ifs <;> simp only [neg_add, add_zero]

private theorem action_add (i j : Fin 3) (F G : Index n → E) (v : Index n) :
    action i j (fun w => F w + G w) v = action i j F v + action i j G v := by
  unfold action
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => slot_add i j (v k)
    (fun b => F (Function.update v k b)) (fun b => G (Function.update v k b))

private theorem action_slot (i j k l : Fin 3) (T : Index (n+1) → E) (a : Fin 3) (v : Index n) :
    action i j (fun w => slot k l a (fun b => T (Fin.cons b w))) v =
      slot k l a (fun b => action i j (fun w => T (Fin.cons b w)) v) := by
  by_cases ha : a = k
  · simp only [slot, ite_eq_left ha]
  by_cases hb : a = l
  · simp only [slot, ite_eq_right ha, ite_eq_left hb]
    unfold action
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [slot]
    split_ifs <;> simp only [neg_zero]
  simp only [slot, ite_eq_right ha, ite_eq_right hb]
  simp [action, slot]

private theorem action_comp_cons (i j k l : Fin 3) (T : Index (n+1) → E)
    (a : Fin 3) (v : Index n) :
    action k l (action i j T) (Fin.cons a v) =
      slot k l a (fun b => slot i j b (fun c => T (Fin.cons c v))) +
      slot k l a (fun b => action i j (fun w => T (Fin.cons b w)) v) +
      (slot i j a (fun b => action k l (fun w => T (Fin.cons b w)) v) +
       action k l (action i j (fun w => T (Fin.cons a w))) v) := by
  simp only [action_cons]
  rw [slot_add, action_add, action_slot]

/-- A bracket identity on one slot extends to all tensor ranks. -/
theorem action_bracket (i j k l p q : Fin 3)
    (h : ∀ (F : Fin 3 → E) (a : Fin 3),
      slot k l a (fun b => slot i j b F) - slot i j a (fun b => slot k l b F) = slot p q a F)
    (T : Index n → E) (v : Index n) :
    action k l (action i j T) v - action i j (action k l T) v = action p q T v := by
  induction n with
  | zero => simp [action]
  | succ n ih =>
    rw [← Fin.cons_self_tail v, action_comp_cons, action_comp_cons, action_cons,
      ← h (fun b => T (Fin.cons b (Fin.tail v))) (v 0), ← ih]
    abel

theorem action_XY (T : Index n → E) (v : Index n) :
    action 0 2 (action 0 1 T) v - action 0 1 (action 0 2 T) v = action 1 2 T v := by
  refine action_bracket 0 1 0 2 1 2 ?_ T v
  intro F a
  fin_cases a <;> simp [slot]

theorem action_YZ (T : Index n → E) (v : Index n) :
    action 1 2 (action 0 2 T) v - action 0 2 (action 1 2 T) v = action 0 1 T v := by
  refine action_bracket 0 2 1 2 0 1 ?_ T v
  intro F a
  fin_cases a <;> simp [slot]

theorem action_ZX (T : Index n → E) (v : Index n) :
    action 0 1 (action 1 2 T) v - action 1 2 (action 0 1 T) v = action 0 2 T v := by
  refine action_bracket 1 2 0 1 0 2 ?_ T v
  intro F a
  fin_cases a <;> simp [slot]

end StressTensor.IsingIII.RadialSpin.Odd.Rank
end
