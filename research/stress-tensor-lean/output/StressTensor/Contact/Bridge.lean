module

public import StressTensor.Contact.Profile
public import StressTensor.Contact.CoarseAgreement
public import StressTensor.Unit.Coarse
public import StressTensor.Ward.Balance

/-! Join the two-scale shell estimates to the physical Ward test.
No sign of a lattice unit is assumed. The coefficient bound is used
only after the signed calibration has been fixed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Unit (Cell Channel CalibratedSigned)
open StressTensor.Affine.Locality (Tail)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ} {o : Origin ν}
    {μ : FieldLaw} {W : WightmanFamily 2} {Δ : ℝ} {l ω ω' δ τ θ d : ℝ}
    {N : ℕ} {K : MixedKernel} {L : ℝ → ℝ × ℝ} {F : Tensor → Cell}

theorem ProfileData.two_scale_at (g : ProfileData ν z L l ω δ τ)
    (h : IsMagneticCFTLimit ν z μ W Δ) (hc : CalibratedSigned ν z L K F d ℓ)
    (ht : CoarseMargin o ω' δ τ θ N) (hq : ∀ j, Nonempty (Mirror.Scalar ν j δ))
    (htail : ∀ j : Channel, Tail ν j.polarization) :
    CoarseAgreement ν z ℓ ω' := by
  refine coarse_agreement h hc.prediction ht g.mass ?_
  intro j
  obtain ⟨w⟩ := g.probe j
  obtain ⟨q⟩ := hq j
  exact (Unit.side_estimate hc j h.1 g.regime (g.size j) w q (htail j) ht.tail).channel
    g.regime ht.width

theorem ProfileData.two_scale (g : ProfileData ν z L l ω δ τ)
    (h : IsMagneticCFTLimit ν z μ W Δ) (hc : CalibratedSigned ν z L K F d ℓ)
    (ht : Margin o ω δ θ) (hq : ∀ j, Nonempty (Mirror.Scalar ν j δ))
    (htail : ∀ j : Channel, Tail ν j.polarization) :
    CoarseAgreement ν z ℓ ω :=
  g.two_scale_at h hc (CoarseMargin.of_regime g.regime ht (by decide : 3 < 4)) hq htail

theorem CoarseAgreement.ward (h : CoarseAgreement ν z ℓ ω) :
    Ward.Calibration ν z ℓ ω :=
  fun _ _ hf _ hH ht => Ward.vanishes_iff.mpr (h.cut hf hH ht)

end StressTensor.Contact
end
