module

public import UniqueCFT.Lattice.Erasure.Pin
public import UniqueCFT.Lattice.ExternalField.Patch

/-! Marginal spin laws on a finite set read through a site map.
The map need not be injective, in particular when wiring one terminal. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable {V W : Type} [Fintype V] [DecidableEq V]

/-- The marginal at U under the single-terminal pinned Gibbs law. -/
def projectedLaw (J : V → V → ℝ) (h : V → ℝ) (x : V) (b : Bool)
    (ρ : W → V) (U : Finset W) (u : ↥U → Bool) : ℝ :=
  ∑ σ, if (fun i : ↥U => σ (ρ i.val)) = u then pinnedLaw J h x b σ else 0

end UniqueCFT.Erasure

end
