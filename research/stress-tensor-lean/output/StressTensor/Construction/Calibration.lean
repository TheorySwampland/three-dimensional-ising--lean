module

public import StressTensor.Construction.Observation
public import StressTensor.Ward.Balance

/-! Fix both microscopic units and the joint kernel before imposing
the all-order displacement identity. The residual coefficient estimate
has the same exponent as the one used to fix the units. -/

@[expose] public section
noncomputable section
namespace StressTensor.Construction

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Unit (Channel CalibratedSigned)
open StressTensor.Affine (MassBound)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {z : ℝ → NormalizationFactor} {μ η : FieldLaw} {R : WightmanFamily 2}
    {Δ β κ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a η}
    {V : Point 2 → ℝ → Ambient η}

/-- All data needed at the last displacement step. Every entry refers
to the same joint kernel, cell parameters and pair of lattice units. -/
structure Calibration (ν : CriticalState) (z : ℝ → NormalizationFactor) (Δ : ℝ) where
  ℓ : ℝ × ℝ
  K : MixedKernel
  L : ℝ → ℝ × ℝ
  l : ℝ
  ω : ℝ
  δ : ℝ
  τ : ℝ
  θ : ℝ
  c : ℝ
  origin : Contact.Origin ν
  margin : Contact.Margin origin ω δ θ
  gap : ω < δ / (2 * (3 + δ))
  profile : Contact.ProfileData ν z L l ω δ τ
  signed : CalibratedSigned ν z L K (Affine.profile ν l ω) τ ℓ
  scalar : ∀ j : Channel, Nonempty (Mirror.Scalar ν j δ)
  nonzero : c ≠ 0
  fusion : Primary.Fusion Δ K c

theorem calibrate (h : IsMagneticCFTLimit ν z μ R Δ) (hl : IsFullScalingLimit ν p η)
    (hcf : IsConformalField η Δ) (hv : Joint.MagneticFamily ν p η z V)
    (Q : Native.Shape hμ) (hr : Lower.Reads ((Q.point hcf).data V).stress)
    (hs : Shear.Simple hμ hcf.1)
    (hb : ∀ i : Channel, MassBound ν i.polarization)
    (hβ : 0 < β) (hκ : 0 < κ)
    (hm : ∀ ω : ℝ, 0 < ω → ω < 1 →
      Measures ν z μ p ((Q.point hcf).data V).stress β κ ω) :
    Nonempty (Calibration ν z Δ) := by
  obtain ⟨L,c,δ,hc,hδ,_,hd,hfu,hf,hafter⟩ := from_shape h hl hcf hv Q hr hs
  obtain ⟨o⟩ := Contact.Origin.exists_origin ν
  obtain ⟨l,ω,τ,θ,hreg,hmargin,hgap,h₁,h₂⟩ := Contact.exists_regime o hδ hκ hβ
  have hp := observations h hl hcf (Q.point hcf) hd hr hf hreg hβ hκ h₁.le h₂.le hb
    (hm ω hreg.cutoff_pos hreg.cutoff_lt_one)
  obtain ⟨K,_,hk⟩ := hd.exists_kernel hl
  obtain ⟨ℓ,hu⟩ := Unit.calibrated_signed h.1 hl hd hk (Affine.profile_covariant ν l ω)
    (hp.signed .bond) (hp.signed .face)
  rw [min_self] at hu
  exact ⟨⟨ℓ,K,L,l,ω,δ,τ,θ,c,o,hmargin,hgap,hp,hu,hafter hk hu,hc,hd.fusion hl hcf.1 hk hfu⟩⟩

namespace Calibration

variable (B : Calibration ν z Δ)

theorem primary (h : IsMagneticCFTLimit ν z μ R Δ) : IsPrimary Δ B.K :=
  primary_of_fusion h B.signed.moving B.signed.prediction B.nonzero B.fusion

theorem overlap (h : IsMagneticCFTLimit ν z μ R Δ) :
    HasSmearedLimit ν z B.ℓ (Agreement.insertion B.K) ∧
    AgreesAtSeparation (Agreement.insertion B.K) ∧
    IsTracelessWithContacts (Agreement.insertion B.K) :=
  Contact.realize h B.signed.moving.separated B.signed.prediction

theorem complete (h : IsMagneticCFTLimit ν z μ R Δ)
    (hc : Ward.Calibration ν z B.ℓ B.ω)
    (hw : ∀ (m : ℕ) (f : Fin m → RealTest), IsCompactFamily f →
      ∀ v : Fin 3 → RealTest, IsCompactFamily v →
        ∃ b, (∀ t, 0 < t → Ward.Covers (Contact.physicalBox b t) t f) ∧
          Ward.Cancellation ν z Δ b f v ∧
          Ward.ShearComparison ν z b B.ω (Ward.project (strain v)) f) :
    ∃! r : ℝ × ℝ, 0 < r.1 ∧ 0 < r.2 ∧
      ∃ (T : StressInsertion) (C : ℝ), 0 < C ∧ IsStressEnergyTensor ν z μ Δ r T C := by
  have ht := (B.overlap h).1
  have hb := (Ward.ward_iff_balance h.1 ht).mp (Ward.ward_of_two_scale h ht hc hw)
  exact fixed h B.signed.moving B.signed.prediction hb B.nonzero B.fusion

end Calibration
end StressTensor.Construction
end
