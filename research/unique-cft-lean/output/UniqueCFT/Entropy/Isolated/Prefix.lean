module

public import UniqueCFT.Entropy.WordAlgebra

/-! Finite history adjoining each mark in increasing order. The
empty history leaves the conditioning algebra unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : VonNeumannAlgebra H} {F : ℕ → VonNeumannAlgebra H} {n : ℕ}

def history (E : VonNeumannAlgebra H) (F : ℕ → VonNeumannAlgebra H) :
    ℕ → VonNeumannAlgebra H
  | 0 => E
  | j+1 => join (history E F j) (F j)

@[simp] theorem history_zero (E : VonNeumannAlgebra H) (F : ℕ → VonNeumannAlgebra H) :
    history E F 0 = E := rfl

theorem history_succ (E : VonNeumannAlgebra H) (F : ℕ → VonNeumannAlgebra H) (j : ℕ) :
    history E F (j+1) = join (history E F j) (F j) := rfl

theorem history_le : history A F n ≤ B ↔ A ≤ B ∧ ∀ j < n, F j ≤ B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [history_succ,join_le,ih,Nat.forall_lt_succ_right,and_assoc]

theorem le_history (E : VonNeumannAlgebra H) (F : ℕ → VonNeumannAlgebra H) (j : ℕ) :
    E ≤ history E F j := (history_le.mp le_rfl).1

theorem mark_le_history (E : VonNeumannAlgebra H) (F : ℕ → VonNeumannAlgebra H)
    {j : ℕ} (hj : j < n) : F j ≤ history E F n :=
  (history_le.mp le_rfl).2 _ hj

theorem history_mono (h : A ≤ B) (F : ℕ → VonNeumannAlgebra H) (n : ℕ) :
    history A F n ≤ history B F n :=
  history_le.mpr ⟨h.trans (le_history _ _ _), fun _ hj => mark_le_history _ _ hj⟩

end UniqueCFT.Entropy.Isolated
end
