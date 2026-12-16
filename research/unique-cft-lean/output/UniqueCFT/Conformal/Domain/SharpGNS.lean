module

public import UniqueCFT.Conformal.Domain.SharpCommutator
public import UniqueCFT.Conformal.Spectrum.Physical
public import UniqueCFT.Conformal.Diamond.BoundedWord

/-! Reduction of the magnetic input to positive imaginary times.
The extension, affiliation, essential self-adjointness and energy
bound are consequences of these tests on the heat range. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D GNS.Spectrum Filter
open scoped InnerProductSpace Topology

variable {R : WightmanFamily 2} {N : ℝ → LocalAlgebra (GNS.vacuum R)}
    {A : RealTest → GNS.space R → GNS.space R}

/-- Only scalar boundary data on the regularized word vectors. -/
def Matches (R : WightmanFamily 2) (f : RealTest) (A : GNS.space R → GNS.space R) : Prop :=
  ∀ u v : List RealTest,
    Tendsto (fun n => ⟪GNS.vector R u,
      A ((timeHeat R).T (HeatField.scale n) (GNS.vector R v))⟫_ℂ) atTop
        (𝓝 (GNS.moment R.W (u.reverse ++ (f :: v))))

/-- A single compact field, tested on positive heat vectors only. -/
structure Test (N : ℝ → LocalAlgebra (GNS.vacuum R)) (f : RealTest)
    (A : GNS.space R → GNS.space R) where
  base : Seed (positiveSpectrum R time time_future) A
  variation : MotionBound (positiveSpectrum R time time_future) A
  localized : ∀ᶠ r in atTop, WeakCommutation (timeHeat R) A (N r).algebra
  boundary : Matches R f A

def realize (R : WightmanFamily 2) (A : RealTest → GNS.space R → GNS.space R)
    (f : RealTest) := extension (timeHeat R) (A f)

theorem magneticInput
    (h : ∀ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) → Test N f (A f)) :
    MagneticInput (timeHeat R) (realize R A) N := by
  intro f hf
  let F := h f hf
  have hc := F.base.small F.variation
  refine ⟨⟨F.base.closed hc, F.boundary⟩, ?_⟩
  filter_upwards [F.localized] with r hr
  exact affiliated (positiveSpectrum R time time_future) F.base.symmetric hc (V := N r) hr

end UniqueCFT.Diamond.Domain.Magnetic
end
