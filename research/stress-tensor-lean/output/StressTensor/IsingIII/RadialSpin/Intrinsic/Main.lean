module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Field.Calibration
import StressTensor.IsingIII.DoubleCone.Local

/-! The tensor field and the scalar subsystem use the same physical
representation. The magnetic chart supplies the required local domain.
The candidate is only assumed affiliated for real compact windows. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open QFTInfra.Foundation UniqueCFT
open QFTInfra.WightmanAxiom (WightmanFamily JointField)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

open UniqueCFT.GNS.Spectrum
open QFTInfra.WightmanAxiom (JointDistribution)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (IsTensorField LocallyRealAffiliated RealAffiliatedOn doubleCone)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z η R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
variable {Λ : Type*} {Y : JointField 2 (GNS.space R) Λ} {σ : Λ}
    {S : JointField.TensorLabel 2 Λ} {V : JointDistribution 2 Λ}

#check @DoubleCone.Vh_local

theorem radial_limit_tensor (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest)
    (ha : IsVanishingMesh a) (hY : IsTensorField Y σ S Δ V) (hm : ∀ v, Y.scalarVector σ v = GNS.vector R v)
    (hl : LocallyRealAffiliated Y S (Edge.localAlg R)) (s : FieldIdentity.Candidate Y S) :
    ∃! u, RadialLimit h p ha s DoubleCone.cone u :=
  radial_limit_of_inclusion h p ha (DoubleCone.Vh_local h).le hY hm hl s

/-- Unique physical detection on the original ordered magnetic words,
with no input point vector or special conformal law for the candidate. -/
theorem detects_tensor (D : RealTime.Source h p ha) (M : RealTime.Unit.Model η R p)
    (Λ : Type) (Y : JointField 2 (GNS.space R) Λ) (σ : Λ)
    (S : JointField.TensorLabel 2 Λ) (V : JointDistribution 2 Λ)
    (hY : IsTensorField Y σ S Δ V) (hm : ∀ v, Y.scalarVector σ v = GNS.vector R v)
    (hl : LocallyRealAffiliated Y S (Edge.localAlg R)) (s : FieldIdentity.Candidate Y S) :
    ∃! c : ℂ, FieldIdentity.Detects h s.points (RealTime.bT D M) c :=
  detects_of_inclusion D M (DoubleCone.Vh_local h).le Λ Y σ S V hY hm hl s

set_option pp.proofs true

#check @radial_limit_tensor
#print axioms radial_limit_tensor
#check @detects_tensor
#print axioms detects_tensor

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
