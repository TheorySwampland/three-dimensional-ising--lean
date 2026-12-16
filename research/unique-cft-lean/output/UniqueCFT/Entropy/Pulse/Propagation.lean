module

public import UniqueCFT.Geometry.Pulse.DevelopAlgebra
public import UniqueCFT.Geometry.Pulse.Slice

/-! Propagation on spacelike time slices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Time-slice propagation using the causal shadow of an open set on a
global strictly spacelike Lipschitz graph. -/
def Propagates (N : Net H) : Prop :=
  ∀ (f : Slice) (U V : Set Point), IsOpen U → IsOpen V →
    (∀ p ∈ U, ∀ q ∈ f.graph, ¬ spacelike p q → q ∈ V) → N.alg U ≤ N.alg V

end UniqueCFT.Entropy.Pulse
end
