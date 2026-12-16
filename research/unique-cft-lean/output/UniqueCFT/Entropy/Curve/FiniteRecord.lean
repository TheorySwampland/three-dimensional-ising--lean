module

public import UniqueCFT.Entropy.WordAlgebra

/-! A finite classical register. Zero projections are allowed so that
each binary family of observations can use the same outcome space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure RecordChart (E : VonNeumannAlgebra H) (n : ℕ) where
  p : Fin n → H →L[ℂ] H
  mem : ∀ i, p i ∈ E
  adjoint : ∀ i, star (p i) = p i
  mul : ∀ i j, p i * p j = if i = j then p i else 0
  total : ∑ i, p i = 1
  expand : ∀ x ∈ E, ∃ c : Fin n → ℂ, x = ∑ i, c i • p i

def FiniteRecord (E : VonNeumannAlgebra H) : Prop :=
  ∃ n, n ≠ 0 ∧ Nonempty (RecordChart E n)

end UniqueCFT.Entropy.PulseWord.Algebra
end
