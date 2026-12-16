module

public import UniqueCFT.Analysis.Rigidity.Velocity.Force
public import UniqueCFT.Analysis.Rigidity.Velocity.LogNormalize

/-! Dual half-space tests for a tree of affine extensions.
At each node the charge is the sum of the child charges. Moving
the common velocity by at most δ r adds δ r times the charge norm
to the available error. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def test (S : Set E) (H : E → Set (E × ℝ)) (B : ℕ) (q δ : ℝ) : ℕ → ℝ → E → E → ℝ → Prop
  | 0, r, x, g, a =>
      ∃ t : ℝ, 0 ≤ t ∧ ∃ h ∈ H x, g = t • h.1 ∧ a = δ*r*‖g‖ + t*h.2
  | n+1, r, x, g, a =>
      ∃ (y h : Fin B → E) (b : Fin B → ℝ),
        (∀ j, y j ∈ S ∧ ‖y j-x‖ ≤ 5*r ∧ test S H B q δ n (q*r) (y j) (h j) (b j)) ∧
        g = ∑ j, h j ∧ a = (∑ j, (b j + ⟪h j,(-Real.log r) • (y j-x)⟫)) + δ*r*‖g‖

def K (S : Set E) (H : E → Set (E × ℝ)) (B : ℕ) (q δ : ℝ) (n : ℕ) (r : ℝ) (x : E) : Set E :=
  {u | ∀ g a, test S H B q δ n r x g a → 0 ≤ ⟪g,u⟫ + a}

end UniqueCFT.Rigidity.Velocity.Grove
end
