module

public import UniqueCFT.Analysis.Rigidity.Chain.Step

/-! An edge can grow slowly while the radii of its endpoints
contract faster. This is enough to decrease the weighted cost. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def MildSpeed (S : Set E) (F : E → ℝ) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (p : ℕ → E), (∀ i ≤ n, p i ∈ S) →
    ∃ V : ℕ → E, (∀ i ≤ n, ‖V i‖ ≤ C*‖p i‖ ∧
      ⟪p i,V i⟫ ≤ -‖p i‖^2/2 ∧ fderiv ℝ F (p i) (V i) ≤ 0) ∧
    ∀ i < n, ⟪p (i+1)-p i,V (i+1)-V i⟫ ≤ ‖p (i+1)-p i‖^2/4

variable {Y : Type*} [NormedAddCommGroup Y]

def MildStep (S : Set Y) (v : Y → ℝ) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (p : ℕ → Y), (∀ i ≤ n, p i ∈ S) →
    ∀ h : ℝ, 0 < h → h ≤ 1/8 → ∃ q : ℕ → Y,
      (∀ i ≤ n, q i ∈ S ∧ ‖q i‖ ≤ (1-h*7/16)*‖p i‖ ∧ v (q i) ≤ v (p i) ∧
        ‖q i-p i‖ ≤ h*C*‖p i‖) ∧
      ∀ i < n, ‖q (i+1)-q i‖ ≤ (1+h*9/32)*‖p (i+1)-p i‖

end UniqueCFT.Rigidity.Chain
end
