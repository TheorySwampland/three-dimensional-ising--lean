module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitCriterion
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitThresholdStep
import Mathlib.Tactic.Positivity

/-! A proper prefix may incur a loss proportional to the longer
chords' remaining flow times the threshold length. The number of
levels is controlled by the packet size. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def Threshold (p : ℕ → E) (J : Fin (n+1) → E) (w : Fin (n+1) → ℝ) (K : ℝ) : Prop :=
  properCost K 0 (gaps (sites Fin.val w)) (fun q => ‖chord p q‖)
    (fun q => ‖flow Fin.val J w q.1‖) (fun q => ⟪flow Fin.val J w q.1,chord p q⟫)

def ThresholdCurrent (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∃ N : ℕ, ∃ B ≥ (0:ℝ), ∃ K ≥ (0:ℝ), ∀ (F : E → ℝ) (p : ℕ → E) (l b a : ℕ → ℝ)
    (n : ℕ), l n = 0 → (∀ i, 0 ≤ l i) →
    let J := fun i : Fin (n+1) => Velocity.current F p l b a i
    ∃ (m : ℕ) (u : Fin m → Fin (n+1) → ℝ),
      (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = 1) ∧ (∀ j, size (u j) ≤ N) ∧
      (∀ j, net J (u j) = 0) ∧
      (∑ j, cost (fun i => ‖p (i+1)-p i‖) n Fin.val J (u j)) ≤
        B * ∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2 ∧
      ∀ j, Threshold p J (u j) K

theorem gaps_card_le_sq {ι : Type*} [Fintype ι] {w : ι → ℝ} {N : ℕ}
    (z : ι → ℕ) (hs : size w ≤ N) : (gaps (sites z w)).card ≤ N^2 := by
  have ht : (sites z w).card ≤ N := card_image_le.trans hs
  refine (card_le_card (filter_subset _ ((sites z w) ×ˢ (sites z w)))).trans ?_
  rw [card_product,sq]
  exact Nat.mul_le_mul ht ht

end UniqueCFT.Rigidity.Velocity.Circuit
end
