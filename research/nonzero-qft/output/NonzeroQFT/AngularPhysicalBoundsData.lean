module

public import NonzeroQFT.AngularInsertionHeight

/-! The operator estimates for the physical angular matrix element on the closed
box containing both choices of signed propagation rectangle. -/

@[expose] public section
noncomputable section
namespace NonzeroQFT

open Complex
open scoped ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

/-- Uniform estimates in the unrecentered angle. A signed subrectangle is free
to use either imaginary direction anywhere inside this real window. -/
structure AngularOperatorWindow (v w : ℂ → H) (Q : Fin 3 → ℂ → Op) (A : ℕ → Op)
    (width height q c B M : ℝ) : Prop where
  selfAdjoint : ∀ n, IsSelfAdjoint (A n)
  cutoffNorm : ∀ n, ‖A n‖ ≤ angularCutoffRadius q c B n
  differentiable : ∀ z : ℂ, |z.re| ≤ width → |z.im| ≤ height →
    DifferentiableAt ℂ v (-conj z) ∧ DifferentiableAt ℂ w z ∧ ∀ l, DifferentiableAt ℂ (Q l) z
  contraction : ∀ l z, ‖Q l z‖ ≤ 1
  endpointNorm : ∀ z : ℂ, |z.re| ≤ width → ‖v (-conj z)‖ ≤ M ∧ ‖w z‖ ≤ M
  endpointTail : ∀ (n : ℕ) (x : ℝ), |x| ≤ width →
    let T := (2 * Real.sqrt B) * Real.exp (-c * Real.exp (angularCutoffRadius q c B n ^ 2 / (16*B)))
    ‖(A (n+1)-A n) ((Q 0 x).adjoint (v (-x)))‖ ≤ T ∧ ‖(A (n+1)-A n) (Q 2 x (w x))‖ ≤ T

end NonzeroQFT
end
