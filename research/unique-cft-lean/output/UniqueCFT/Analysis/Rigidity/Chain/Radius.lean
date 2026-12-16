module

public import UniqueCFT.Analysis.Rigidity.Chain.Bound

/-! Chain bounds with a small common radius in the multiplicative
constant. The same radius appears in the error on each chord. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]

def Chain.radiusCost (v : E → ℝ) (σ : ℝ → ℝ) (x y : E) :=
  (v x+v y+σ ‖y-x‖)*‖y-x‖

variable [NormedSpace ℝ E]

def Chain.RadiusBound (S : Set E) (v : E → ℝ) (ω : Form E) (C : ℝ) (σ : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (p : ℕ → E), (∀ i ≤ n, p i ∈ S) → v (p 0) = 0 → v (p n) = 0 →
    |work ω p n| ≤ C * ∑ i ∈ Finset.range n, Chain.radiusCost v σ (p i) (p (i+1))

structure WeakPrimitive (S : Set E) (v : E → ℝ) (ω : Form E) (H : E → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  vanishes : ∀ x ∈ S, v x = 0 → H x = 0
  close : ∀ ε : ℝ, 0 < ε → ∃ δ > (0:ℝ), ∀ x ∈ S, ∀ y ∈ S, ‖y-x‖ ≤ δ →
    |H y-H x-edge ω x y| ≤ C*(v x+v y+ε)*‖y-x‖

end UniqueCFT.Rigidity
end
