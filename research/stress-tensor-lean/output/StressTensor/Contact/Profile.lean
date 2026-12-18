module

public import StressTensor.Contact.Regime
public import StressTensor.Unit.ShrinkingSigned
public import StressTensor.Affine.Size
public import StressTensor.Affine.Character

/-! The two actual affine increment channels suffice. The result applies
before a choice of signs for the lattice units, and its tensor comparison
is independent of any chosen trace part of the affine increment. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Unit (Cell Channel CalibratedSigned Regime)
open StressTensor.Affine (profile profile_size profile_covariant profile_character frame MassBound)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {μ : FieldLaw} {W : WightmanFamily 2} {Δ : ℝ} {o : Origin ν}
    {l ω δ τ θ d : ℝ} {L : ℝ → ℝ × ℝ} {K : MixedKernel}

/-- Only the original spin-space one-cell second moments and the two
signed channel probes enter in addition to the mirror estimates. -/
structure ProfileData (ν : CriticalState) (z : ℝ → NormalizationFactor) (L : ℝ → ℝ × ℝ)
    (l ω δ τ : ℝ) : Prop where
  regime : Regime l ω δ τ
  mass : ∀ j : Channel, MassBound ν j.polarization
  mirror : ∀ j : Channel, (profile ν l ω j.polarization).MirrorFit ν j δ
  probe : ∀ j : Channel, Nonempty ((profile ν l ω j.polarization).Witness ν z L j τ)

namespace ProfileData

variable (g : ProfileData ν z L l ω δ τ)
include g

theorem size (j : Channel) : (profile ν l ω j.polarization).Size ν l ω :=
  profile_size g.regime (g.mass j)

theorem signed (j : Channel) : (profile ν l ω j.polarization).SignedEstimate ν z L j τ :=
  ⟨⟨l,ω,δ,g.regime,g.size j,g.mirror j⟩,g.probe j⟩

theorem agreement (h : IsMagneticCFTLimit ν z μ W Δ)
    (hc : CalibratedSigned ν z L K (profile ν l ω) d ℓ) (ht : Margin o ω δ θ) :
    AffineAgreement ν z ℓ (profile ν l ω) := by
  refine affine_agreement h hc.prediction hc.power hc.approximation g.regime g.size
    (profile_covariant ν l ω) frame (profile_character ν l ω) ?_ ht.gain
  intro j
  obtain ⟨w⟩ := g.probe j
  exact controlled g.regime (g.size j) hc.prediction
    (hc.shrinking_of_witness j h.1 g.regime (g.size j) (g.mirror j) w)
    ht.positive ht.gap ht.cutoff

/-- All conclusions use one signed pair of lattice normalizations and
the same insertion. The positivity of those units is a later question. -/
theorem realize_signed (h : IsMagneticCFTLimit ν z μ W Δ) (ht : Margin o ω δ θ)
    {p : NormalizationTest} {η : FieldLaw} {D : Joint.ShellData η}
    (hη : IsFullScalingLimit ν p η) (hs : Joint.Strong ν p η z L D)
    (hr : Joint.Represents D K) :
    ∃ ℓ : ℝ × ℝ, CalibratedSigned ν z L K (profile ν l ω) τ ℓ ∧
      AffineAgreement ν z ℓ (profile ν l ω) ∧
      HasSmearedLimit ν z ℓ (Agreement.insertion K) ∧
      AgreesAtSeparation (Agreement.insertion K) ∧
      IsTracelessWithContacts (Agreement.insertion K) := by
  obtain ⟨b,hb⟩ := Unit.calibrated_signed h.1 hη hs hr (profile_covariant ν l ω)
    (g.signed .bond) (g.signed .face)
  rw [min_self] at hb
  exact ⟨b,hb,g.agreement h hb ht,realize h hb.moving.separated hb.prediction⟩

end ProfileData
end StressTensor.Contact
end
