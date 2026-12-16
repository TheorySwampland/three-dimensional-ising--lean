module

public import UniqueCFT.Analysis.Rigidity.Velocity.Circuit

/-! A positive decomposition into small balanced families with a
uniform bound on the total ordered transport cost. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

def Sparse (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ {ι : Type} [Fintype ι]
    (d : ℕ → ℝ) (n : ℕ) (z : ι → ℕ) (v : ι → E) (w : ι → ℝ),
    (∀ k, 0 ≤ d k) → (∀ i, z i ≤ n) → (∀ i, 0 ≤ w i) → net v w = 0 →
    ∃ (m : ℕ) (u : Fin m → ι → ℝ), (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = w i) ∧
      (∀ j, size (u j) ≤ N) ∧ (∀ j, net v (u j) = 0) ∧
      (∑ j, cost d n z v (u j)) ≤ C * cost d n z v w

end UniqueCFT.Rigidity.Velocity.Circuit
end
