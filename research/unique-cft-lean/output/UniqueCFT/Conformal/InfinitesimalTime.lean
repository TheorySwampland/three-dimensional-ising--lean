module

public import UniqueCFT.Conformal.Infinitesimal

/-! The scalar Ward equation on configurations distinguished by the time projection. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory

/-- The time direction alone suffices on configurations with distinct times.
This is the region reached by continuation from strictly ordered times. -/
def TimeWardIdentity (Δ : ℝ) (K : CorrelationKernel) : Prop :=
  ∀ (n : ℕ) (x : Config 2 n), Function.Injective (fun i => x i 0) →
    fderiv ℝ (K n) x (fun i => wardVector (Pi.single 0 1) (x i)) +
      (2 * Δ * ∑ i, x i 0) * K n x = 0

end UniqueCFT
end
