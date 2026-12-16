module

public import UniqueCFT.Conformal.Domain.TraceBoundary
public import UniqueCFT.Conformal.Magnetic.TraceLimit
public import IsingI.Auxiliary

/-! Regular magnetic operators for every actual Ising tangent. Neither a
power law nor a full scaling limit is assumed. The represented plane
and the real-time translations belong to the given reconstruction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open Diamond.Domain Diamond.Domain.Magnetic
open Diamond.Domain.Magnetic.Plane (Profile Exhausts)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {N : ℝ → LocalAlgebra (GNS.vacuum R)}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)

def traceProfile : Profile.Regular Profile.standard hμ :=
  Profile.standard.regular_radial hμ
    (EuclideanField.subsequential_limit_has_correlation_kernel ν p a μ hμ).choose_spec

def magneticField := (traceProfile hμ).field hR

include hμ hR

theorem regularFields (f : RealTest) (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    Nonempty (Edge.Regular R f) := (traceProfile hμ).regularFields hR f hf

theorem essentialFields : Edge.EssentialFields R := (traceProfile hμ).essentialFields hR

theorem magneticInput_of_exhaustion (hn : Exhausts N) :
    Diamond.MagneticInput (timeHeat R) (magneticField hμ hR) N :=
  (traceProfile hμ).magneticInput hR hn

end UniqueCFT.GNS.Spectrum.Wick
end
