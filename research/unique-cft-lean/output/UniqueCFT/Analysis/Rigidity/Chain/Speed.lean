module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! Simultaneous velocities need only decrease the scalar observable
to first order. The inward inequalities concern the current radius
of each point and the lengths of consecutive edges. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Speed (S : Set E) (F : E → ℝ) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (p : ℕ → E), (∀ i ≤ n, p i ∈ S) →
    ∃ V : ℕ → E, (∀ i ≤ n, ‖V i‖ ≤ C*‖p i‖ ∧
      ⟪p i,V i⟫ ≤ -‖p i‖^2/2 ∧ fderiv ℝ F (p i) (V i) ≤ 0) ∧
    ∀ i < n, ⟪p (i+1)-p i,V (i+1)-V i⟫ ≤ -‖p (i+1)-p i‖^2/2

end UniqueCFT.Rigidity.Chain
end
