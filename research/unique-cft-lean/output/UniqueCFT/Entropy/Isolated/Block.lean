module

public import UniqueCFT.Entropy.Isolated.Prefix
public import UniqueCFT.Entropy.WordVacuum
public import UniqueCFT.Entropy.WordProduct
import Mathlib.Tactic.Linarith

/-! The nonempty marked prefix and its two conditional readings.
Subtracting the finite-factor chain identities cancels all
unconditional mutual information terms. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {E D A : VonNeumannAlgebra H} {F : ℕ → VonNeumannAlgebra H} {n : ℕ}

def block (F : ℕ → VonNeumannAlgebra H) : ℕ → VonNeumannAlgebra H
  | 0 => F 0
  | j+1 => join (block F j) (F (j+1))

theorem history_block (E : VonNeumannAlgebra H) (F : ℕ → VonNeumannAlgebra H) (j : ℕ) :
    history E F (j+1) = join E (block F j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [history_succ,ih,join_assoc,block]

theorem block_le : block F n ≤ A ↔ ∀ j ≤ n, F j ≤ A := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [block,join_le,ih]
    simp only [← Nat.lt_succ_iff, Nat.forall_lt_succ_right]

theorem block_factor (v : Vacuum Ω) (hf : ∀ j, Factor (F j))
    (ha : ∀ i j, i < j → Apart (F i) (F j)) (n : ℕ) : Factor (block F n) := by
  have : Nontrivial H := ⟨Ω,0,fun he => by simpa [he] using v.unit⟩
  induction n with
  | zero => exact hf 0
  | succ n ih =>
    exact ih.join_factor (hf _) (block_le.mpr fun j hj => ha _ _ (Nat.lt_succ_of_le hj))

theorem block_difference (v : Vacuum Ω) (hf : ∀ j, Factor (F j))
    (ha : ∀ i j, i < j → Apart (F i) (F j))
    (he : Apart E (block F n)) (hd : Apart D (block F n)) :
    (∑ j ∈ Finset.range (n+1), (mutualInfo Ω (F j) (history E F j) -
      mutualInfo Ω (F j) (history D F j))) =
      mutualInfo Ω (block F n) E - mutualInfo Ω (block F n) D := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    have he' := he.mono le_rfl (show block F n ≤ block F (n+1) from le_join_left _ _)
    have hd' := hd.mono le_rfl (show block F n ≤ block F (n+1) from le_join_left _ _)
    have hi : Apart (block F n) (F (n+1)) :=
      block_le.mpr fun j hj => ha _ _ (Nat.lt_succ_of_le hj)
    have h₁ := v.finite (block_factor v hf ha n) (hf _) hi he'
      (he.mono le_rfl (show F (n+1) ≤ block F (n+1) from le_join_right _ _))
    have h₂ := v.finite (block_factor v hf ha n) (hf _) hi hd'
      (hd.mono le_rfl (show F (n+1) ≤ block F (n+1) from le_join_right _ _))
    rw [Finset.sum_range_succ, ih he' hd', history_block,history_block,block]
    linarith only [h₁,h₂]

end UniqueCFT.Entropy.Isolated
end
