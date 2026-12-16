module

public import UniqueCFT.Analysis.Modular.Algebra
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! A modular family is initially known to be entire only on the vacuum.
Bounds on strips control the operator and both vacuum vectors separately. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Hypotheses on an operator orbit prior to using cyclicity of the commutant. -/
structure AnalyticFamily (M : VonNeumannAlgebra E) (Ω : E) (A : ℂ → E →L[ℂ] E) : Prop where
  mem : ∀ z, A z ∈ M
  bound : ∀ r : ℝ, 0 ≤ r → ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.re| ≤ r →
    ‖A z‖ ≤ C * Real.exp (Real.pi * |z.im|)
  vacuum : Differentiable ℂ (fun z => A z Ω)
  left : ∀ r : ℝ, 0 ≤ r → ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.re| ≤ r → ‖A z Ω‖ ≤ C
  right : ∀ r : ℝ, 0 ≤ r → ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.re| ≤ r → ‖star (A z) Ω‖ ≤ C
  kms : ∀ z, ∀ X ∈ M, inner ℂ Ω (A z (X Ω)) = inner ℂ Ω (X (A (z + 1) Ω))

end UniqueCFT.Modular
end
