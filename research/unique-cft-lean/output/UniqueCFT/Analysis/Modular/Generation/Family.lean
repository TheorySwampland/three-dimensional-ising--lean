module

public import UniqueCFT.Analysis.Modular.Analytic.Basic
public import UniqueCFT.Analysis.Modular.Conjugation

/-! A smooth operator orbit has vacuum evolution on the imaginary axis
and the reflected vacuum vector at the midpoint of the real strip. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Filter
open scoped ComplexConjugate Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω : E}

/-- A self-adjoint analytic orbit with the prescribed modular vacuum values. -/
structure SmoothFamily (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (A : ℂ → E →L[ℂ] E) : Prop extends AnalyticFamily M Ω A where
  adj : ∀ z, star (A z) = A (-conj z)
  orbit : ∀ t : ℝ, motion (standard h h') t (A 0 Ω) =
    A (-(t : ℂ) * Complex.I / (2 * Real.pi)) Ω
  reflect : polar (standard h h') (A 0 Ω) = A (1 / 2) Ω

/-- Approximation of every vector in the real vacuum space by values
at zero of smooth orbits. -/
def SmoothCore (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) : Prop :=
  ∀ x ∈ localSpace M Ω, ∃ A : ℕ → ℂ → E →L[ℂ] E,
    (∀ n, SmoothFamily h h' (A n)) ∧ Tendsto (fun n => A n 0 Ω) atTop (𝓝 x)

end UniqueCFT.Modular
end
