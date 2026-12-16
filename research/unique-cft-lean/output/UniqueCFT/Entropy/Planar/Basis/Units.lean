module

public import UniqueCFT.Entropy.Planar.Basis.Exhaustion
public import UniqueCFT.Entropy.Planar.Basis.Sequence
public import UniqueCFT.Entropy.Planar.Basis.Total

/-! A full abelian update corner with arbitrarily many disjoint
conditionally positive events generates a countable system of matrix
units. Polar normalization keeps all columns in the given algebra,
even when no positive lower bound on event probabilities is available. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open TopologicalSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] {S : VonNeumannAlgebra H} {Q : Op H}

/-- Conditional orthogonalization, with the update projection as
the first diagonal unit. -/
theorem exists_countableUnits (hQ : Q ∈ S) (hp : IsStarProjection Q)
    (hc : AbelianCorner Q S) (hf : FullCorner Q S) (hr : Reserve Q S) :
    ∃ u : CountableUnits S, u.e 0 0 = Q := by
  obtain ⟨y, hy, htotal⟩ := hf.sequence
  obtain ⟨v, hv, hv₀, hcover⟩ := Basis.columns_of_sequence hQ hp hc hr hy
  exact Basis.units_of_columns hp htotal hv hv₀ hcover

end UniqueCFT.Entropy.Planar
end
