module

public import UniqueCFT.Conformal.Pressure.Detector
public import UniqueCFT.Analysis.Modular.Logarithm.Derivative
public import UniqueCFT.Analysis.Modular.Core

/-! A physical relative modular vector represented on an auxiliary
standard corner. The contraction reads off its physical component.
The graph partner may have norm less than one in a singular state. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open UniqueCFT.Modular PulseWord.Algebra

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure RelativeOrbit (M : VonNeumannAlgebra H) (Ω ψ : H) where
  E : Type u
  [normed : NormedAddCommGroup E]
  [innerSpace : InnerProductSpace ℂ E]
  [complete : CompleteSpace E]
  S : StandardSubspace E
  x : E
  J : E →L[ℂ] H
  norm : ‖x‖ = 1
  contraction : ∀ y, ‖J y‖ ≤ ‖y‖
  initial : J x = ψ
  graph : ∃ y, Graph S x y ∧ ‖y‖ ≤ 1
  score : ∀ t : ℝ, 0 < t → Logarithm.resValue S x t =
    FiniteChain.score M (expect ψ) (expect Ω) t

attribute [instance] RelativeOrbit.normed RelativeOrbit.innerSpace RelativeOrbit.complete

namespace RelativeOrbit

variable {M : VonNeumannAlgebra H} {Ω ψ : H} (o : RelativeOrbit M Ω ψ)

/-- Real modular time in the normalization of the wedge action. -/
def real (t : ℝ) : H := o.J (motion o.S t o.x)

end RelativeOrbit
end UniqueCFT.Entropy.Pressure
end
