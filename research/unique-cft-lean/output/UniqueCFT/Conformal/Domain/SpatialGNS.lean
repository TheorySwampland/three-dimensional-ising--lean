module

public import UniqueCFT.Conformal.Domain.SpatialDerivative

/-! Magnetic input on the original reconstructed Hilbert space,
from the sharp-time field and ordinary localized matrix elements.
The time integration, energy graph and self-adjoint extension are all
constructed on this space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D GNS.Spectrum Filter

variable {R : WightmanFamily 2} {N : ℝ → LocalAlgebra (GNS.vacuum R)}
    {A : RealTest →ₗ[ℝ] ℝ → GNS.space R → GNS.space R}

/-- The real-time field on the algebraic positive heat range. -/
def integrated (R : WightmanFamily 2)
    (A : RealTest →ₗ[ℝ] ℝ → GNS.space R → GNS.space R) (f : RealTest) :=
  smear (GNS.timeGroup R time) (A f)

theorem Spatial.magneticInput (P : Spatial (positiveSpectrum R time time_future) A)
    (hl : ∀ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) →
      ∀ᶠ r in atTop, LocalSlices (timeHeat R) (A f) (N r).algebra)
    (hm : ∀ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) →
      Matches R f (integrated R A f)) :
    MagneticInput (timeHeat R) (realize R (integrated R A)) N := by
  apply Magnetic.magneticInput
  intro f hf
  let F := Classical.choice (P.exists_slice hf)
  let G := Classical.choice (P.exists_slice (derivativeTest_compact hf))
  exact ⟨F.seed, F.motion G (P.derivative hf),
    (hl f hf).mono fun _ h => F.weakCommutation h, hm f hf⟩

end UniqueCFT.Diamond.Domain.Magnetic
end
