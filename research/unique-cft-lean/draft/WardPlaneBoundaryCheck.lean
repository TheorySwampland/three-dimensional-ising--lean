import UniqueCFT.Conformal.Domain.PlaneBoundary
import UniqueCFT.Conformal.Domain.TraceEstimate

open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

attribute [local instance] Wick.plane_le

theorem checked_plane_boundary {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)
    {P : Profile} (D : P.Regular hμ) :
    Boundary (Wick.identification hμ hR) D.reading (Wick.receiving hμ hR) :=
  Wick.boundary hμ hR (D.estimate hR) D.trace

#print axioms Wick.exists_compact_integral
#print axioms Wick.standardInsertion
#print axioms Wick.Plane.inserted_word
#print axioms Wick.Plane.smeared_tendsto
#print axioms Wick.word_boundary
#print axioms Wick.boundary
#print axioms Wick.magneticInput
#print axioms checked_plane_boundary
