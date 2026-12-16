module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSummation
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Test a balanced packet against nondecreasing scalar functions in
one orthonormal frame. Every coordinate has its own test function. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    {n : ℕ} {p : ℕ → E} {J : Fin (n+1) → E} {w : Fin (n+1) → ℝ}
    {B : OrthonormalBasis ι ℝ E}

def MonotoneWork (B : OrthonormalBasis ι ℝ E) (p : ℕ → E)
    (J : Fin (n+1) → E) (w : Fin (n+1) → ℝ) : Prop :=
  ∀ r : ι, ∀ φ : ℝ → ℝ, Monotone φ →
    (∑ i, w i * ⟪J i,B r⟫ * φ ⟪B r,p i⟫) ≤ 0

theorem MonotoneWork.gaps (h : MonotoneWork B p J w) (hn : net J w = 0)
    (r : ι) (φ : ℝ → ℝ) (hφ : Monotone φ) :
    0 ≤ ∑ q ∈ gaps (sites Fin.val w), ⟪flow Fin.val J w q.1,B r⟫ *
      (φ ⟪B r,p q.2⟫ - φ ⟪B r,p q.1⟫) := by
  have he := gap_sum hn (fun i => φ ⟪B r,p i⟫ • B r)
  simp only [← sub_smul,real_inner_smul_right,real_inner_smul_left,
    mul_comm (φ _ - φ _),mul_comm (φ _)] at he
  rw [← neg_nonpos,← he]
  exact h r φ hφ

end UniqueCFT.Rigidity.Velocity.Circuit
end
