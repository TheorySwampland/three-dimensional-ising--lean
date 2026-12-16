module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition

/-! Special conformal transformations on Euclidean three-space.
The formulas are used away from their poles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory
open scoped BigOperators

/-- Squared Euclidean length in the spacetime coordinates. -/
def sqLength (x : Point 2) : ℝ := x ⬝ᵥ x

/-- Inverse local length factor of a special conformal transformation. -/
def specialDenom (b x : Point 2) : ℝ := 1 - 2 * (b ⬝ᵥ x) + sqLength b * sqLength x

/-- The special conformal map with parameter b, used away from its pole. -/
def specialMap (b x : Point 2) : Point 2 := (specialDenom b x)⁻¹ • (x - sqLength x • b)

end UniqueCFT
end
