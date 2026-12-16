module

public import UniqueCFT.Conformal.Diamond.Ward
public import UniqueCFT.Conformal.Tube.Euclidean
import UniqueCFT.Lattice.TwoPoint.Dimension

/-! End-to-end implication for one prescribed Ising tangent. The same
Wightman family is used for the real-time word identities and the
Euclidean continuation. The small-window exponent bound follows from
the lattice estimates for this scale-covariant tangent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ} {K : CorrelationKernel}

/-- The local diamond inputs suffice for the time Ward identity on
the very same field, with no independent dimension bound assumed. -/
theorem HasDiamondData.time_ward_identity (h : HasDiamondData E Δ R.W)
    (hR : IsWightmanReconstruction μ R) (hK : RepresentsSeparatedMoments μ K)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ) :
    TimeWardIdentity Δ K := by
  have hΔ := (TwoPoint.dimension_bounds hμ hs hK).2
  exact (h.realTimeWard (by linarith)).time_ward_identity hR hK hμ

/-- Scalar cap and common-height identities, the ordinary field motions
and the common-domain inputs force conformal covariance of this kernel. -/
theorem HasDiamondData.conformal (h : HasDiamondData E Δ R.W)
    (hR : IsWightmanReconstruction μ R) (hK : RepresentsSeparatedMoments μ K)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ) :
    IsConformallyCovariant Δ K := by
  have hΔ := (TwoPoint.dimension_bounds hμ hs hK).2
  exact (h.realTimeWard (by linarith)).conformal hR hK hμ hs

end UniqueCFT.Diamond
end
