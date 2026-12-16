module

public import UniqueCFT.Analysis.Rigidity.Chain.Speed

/-! One exact step of simultaneous radial contraction.
The inner product used to construct the step is no longer required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

variable {E : Type*} [NormedAddCommGroup E]

def Step (S : Set E) (v : E → ℝ) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (p : ℕ → E), (∀ i ≤ n, p i ∈ S) →
    ∀ h : ℝ, 0 < h → h ≤ 1 → ∃ q : ℕ → E,
      (∀ i ≤ n, q i ∈ S ∧ ‖q i‖ ≤ (1-h/4)*‖p i‖ ∧ v (q i) ≤ v (p i) ∧
        ‖q i-p i‖ ≤ h*C*‖p i‖) ∧
      ∀ i < n, ‖q (i+1)-q i‖ ≤ (1-h/4)*‖p (i+1)-p i‖

end UniqueCFT.Rigidity.Chain
end
