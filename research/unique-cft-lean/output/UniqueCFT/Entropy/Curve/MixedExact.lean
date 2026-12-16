module

public import UniqueCFT.Entropy.WordAlgebra
public import Mathlib.Analysis.Complex.Basic

/-! The closure inclusion needed for upper transfer of a mixed window.
The classical part of the record appears on both sides. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open PulseWord.Algebra Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def MixedExact (M D : Set ℂ → VonNeumannAlgebra H) (A P : Set ℂ) : Prop :=
  (join (M (closure (A ∪ P))ᶜ) (D P)).commutant ≤ join (M A) (D P)

end UniqueCFT.Entropy.Sweep.Curve
end
