module

public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Count
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.FinCases

/-! Color parity for the four real characters of two commuting mirrors.
The two double-odd patterns differ by one of every color. -/

@[expose] public section
namespace StressTensor.ParityBridge

def parity {n : ℕ} (c : Fin n → Fin 4) (i : Fin 4) : ℕ := (List.ofFn c).count i % 2

def first : Fin 4 → ℕ := ![0, 1, 1, 0]
def second : Fin 4 → ℕ := ![1, 0, 0, 1]

def Paired {n : ℕ} (c : Fin n → Fin 4) : Prop := ∀ i, Even ((List.ofFn c).count i)

variable {m n : ℕ} {c : Fin n → Fin 4} {d : Fin m → Fin 4}

theorem parity_append (i : Fin 4) :
    parity (Fin.append c d) i = (parity c i + parity d i) % 2 := by
  rw [parity, List.ofFn_fin_append, List.count_append, Nat.add_mod]
  rfl

theorem paired_append (h : parity c = parity d) : Paired (Fin.append c d) := by
  intro i
  rw [Nat.even_iff]
  change parity (Fin.append c d) i = 0
  rw [parity_append, h]
  omega

theorem paired_append_iff : Paired (Fin.append c d) ↔ parity c = parity d := by
  refine ⟨fun h => funext fun i => ?_, paired_append⟩
  have hi := Nat.even_iff.mp (h i)
  rw [List.ofFn_fin_append, List.count_append] at hi
  unfold parity
  omega

@[simp] theorem parity_id : ∀ i, parity (id : Fin 4 → Fin 4) i = 1 := by decide

theorem switch_first (h : parity c = first) :
    parity (Fin.append c (id : Fin 4 → Fin 4)) = second := by
  funext i
  rw [parity_append, parity_id, h]
  fin_cases i <;> rfl

theorem switch_second (h : parity c = second) :
    parity (Fin.append c (id : Fin 4 → Fin 4)) = first := by
  funext i
  rw [parity_append, parity_id, h]
  fin_cases i <;> rfl

theorem align (hc : parity c = first ∨ parity c = second)
    (hd : parity d = first ∨ parity d = second) :
    Paired (Fin.append c d) ∨ Paired (Fin.append (Fin.append c (id : Fin 4 → Fin 4)) d) := by
  rw [paired_append_iff, paired_append_iff]
  rcases hc with h | h <;> rcases hd with g | g
  · exact Or.inl (h.trans g.symm)
  · exact Or.inr ((switch_first h).trans g.symm)
  · exact Or.inr ((switch_second h).trans g.symm)
  · exact Or.inl (h.trans g.symm)

end StressTensor.ParityBridge
