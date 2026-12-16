module

public import UniqueCFT.Analysis.Rigidity.Primitive

/-! Bounds for arbitrary finite paths whose endpoints are zeros.
The error per edge may use any modulus vanishing at zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]

def cost (v : E → ℝ) (σ : ℝ → ℝ) (x y : E) :=
  (‖x‖+‖y‖)*(v x+v y+σ ‖y-x‖)*‖y-x‖

variable [NormedSpace ℝ E]

def Bound (S : Set E) (v : E → ℝ) (ω : Form E) (C : ℝ) (σ : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (p : ℕ → E), (∀ i ≤ n, p i ∈ S) → v (p 0) = 0 → v (p n) = 0 →
    |work ω p n| ≤ C * ∑ i ∈ Finset.range n, cost v σ (p i) (p (i+1))

end UniqueCFT.Rigidity.Chain
end
