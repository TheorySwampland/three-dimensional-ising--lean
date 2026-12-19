module

public import StressTensor.IsingIII.TTT.Wick.Green
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.GroupTheory.Perm.Sign

/-! Normal ordering forbids all self-contractions in the fermion
pairing permutation. At two and three insertions each remaining
permutation is a single cycle. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

/-- The permutation pairs the outgoing field with an incoming field at
a different vertex. At larger arities it can have several components. -/
abbrev FermiCycle (n : ℕ) := {σ : Equiv.Perm (Fin n) // ∀ i, σ i ≠ i}

/-- The Grassmann sign in the alternating field and conjugate-field order. -/
def loopSign {n : ℕ} (c : FermiCycle n) : ℝ :=
  (-1 : ℝ) ^ n * ((Equiv.Perm.sign c.val : ℤˣ) : ℤ)

def swapCycle : FermiCycle 2 :=
  ⟨Equiv.swap 0 1, by intro i; fin_cases i <;> decide⟩

def forwardCycle : FermiCycle 3 :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by intro i; fin_cases i <;> decide⟩

def reverseCycle : FermiCycle 3 :=
  ⟨Equiv.swap 1 2 * Equiv.swap 0 1, by intro i; fin_cases i <;> decide⟩

theorem cycle_two_order (σ : FermiCycle 2) : σ.val 0 = 1 ∧ σ.val 1 = 0 := by
  have h₀ := σ.property 0
  have h₁ := σ.property 1
  omega

/-- No fixed point and injectivity leave precisely the two cyclic orders. -/
theorem cycle_three_order (σ : FermiCycle 3) :
    (σ.val 0 = 1 ∧ σ.val 1 = 2 ∧ σ.val 2 = 0) ∨
    (σ.val 0 = 2 ∧ σ.val 1 = 0 ∧ σ.val 2 = 1) := by
  have h₀ := σ.property 0
  have h₁ := σ.property 1
  have h₂ := σ.property 2
  have h₀₁ := σ.val.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have h₀₂ := σ.val.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have h₁₂ := σ.val.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  omega

/-- Following the outgoing edge twice from the initial vertex. -/
theorem cycle_three_path (σ : FermiCycle 3) :
    ![0, σ.val 0, σ.val (σ.val 0)] =
      if σ.val 0 = 1 then ![0, 1, 2] else ![0, 2, 1] := by
  rcases cycle_three_order σ with ⟨h₀, h₁, _⟩ | ⟨h₀, _, h₂⟩
  · rw [h₀, h₁, ite_eq_left rfl]
  · rw [h₀, h₂, ite_eq_right (by decide : (2 : Fin 3) ≠ 1)]

theorem cycle_two_univ : (Finset.univ : Finset (FermiCycle 2)) = {swapCycle} := by
  apply Finset.ext
  intro σ
  simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  obtain ⟨h₀, h₁⟩ := cycle_two_order σ
  apply Subtype.ext
  apply Equiv.ext
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

theorem cycle_three_univ :
    (Finset.univ : Finset (FermiCycle 3)) = {forwardCycle, reverseCycle} := by
  apply Finset.ext
  intro σ
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases cycle_three_order σ with ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩
  · left
    apply Subtype.ext
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  · right
    apply Subtype.ext
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂

theorem swap_sign : loopSign swapCycle = -1 := by
  norm_num [loopSign, swapCycle, Equiv.Perm.sign_swap]

theorem forward_sign : loopSign forwardCycle = -1 := by
  norm_num [loopSign, forwardCycle, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap]

theorem reverse_sign : loopSign reverseCycle = -1 := by
  norm_num [loopSign, reverseCycle, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap]

theorem cycle_two (a : ℝ) :
    (∑ σ : FermiCycle 2, loopSign σ * a) = -a := by
  rw [cycle_two_univ, Finset.sum_singleton, swap_sign, neg_one_mul]

theorem cycle_three (a b : ℝ) :
    (∑ σ : FermiCycle 3, loopSign σ * (if σ.val 0 = 1 then a else b)) = -(a + b) := by
  have hf : forwardCycle.val 0 = 1 := rfl
  have hr : reverseCycle.val 0 = 2 := rfl
  have hne : forwardCycle ≠ reverseCycle := by
    intro he
    rw [he, hr] at hf
    contradiction
  rw [cycle_three_univ, Finset.sum_pair hne, hf, hr, ite_eq_left rfl,
    ite_eq_right (by decide : (2 : Fin 3) ≠ 1), forward_sign, reverse_sign]
  ring

end StressTensor.IsingIII.TTT.Wick
end
