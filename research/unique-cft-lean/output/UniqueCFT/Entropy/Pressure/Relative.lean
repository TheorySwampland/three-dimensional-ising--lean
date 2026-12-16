module

public import UniqueCFT.Entropy.FiniteChain.Score

/-! Vector-state relative entropy with an explicit finiteness condition.
The first vector is the reference. The underlying real integral is
used only in the finite regime. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open PulseWord.Algebra MeasureTheory Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Relative entropy of the state of ψ with respect to the state of Ω. -/
abbrev D (M : VonNeumannAlgebra H) (Ω ψ : H) :=
  FiniteChain.relative M (expect ψ) (expect Ω)

/-- Finiteness of the vector-state integral, including its absolute
integrability at both endpoints. -/
abbrev FiniteD (M : VonNeumannAlgebra H) (Ω ψ : H) :=
  IntegrableOn (Kosaki.integrand (FiniteChain.score M (expect ψ) (expect Ω))) (Ioi 0)

end UniqueCFT.Entropy.Pressure
end
