module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Field.Basic
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Detection.Main
import StressTensor.IsingIII.RealTime.Candidate.Observation

/-! Apply the shared tensor-field assumptions on the original Hilbert
space. The only geometric input to this step concerns the magnetic net
itself and is independent of the joint field. -/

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

theorem radial_limit_of_inclusion (h : IsMagneticCFTLimit ν z η R Δ)
    (p : NormalizationTest) (ha : IsVanishingMesh a)
    (hN : Geometry.Wedge.conjugate (DoubleCone.Vh h) (Edge.localAlg R DoubleCone.cone) ≤
      Modular.Bisognano.right R)
    (hY : IsTensorField Y σ S Δ V) (hm : ∀ v, Y.scalarVector σ v = GNS.vector R v)
    (hl : LocallyRealAffiliated Y S (Edge.localAlg R)) (s : FieldIdentity.Candidate Y S) :
    ∃! u, RadialLimit h p ha s DoubleCone.cone u :=
  exists_unique_radial_limit h p ha s DoubleCone.isOpen_cone DoubleCone.zero_mem_cone
    hN (affiliated_unit hl) (field_dilations h hY hm)

theorem detects_of_inclusion (D : RealTime.Source h p ha) (M : RealTime.Unit.Model η R p)
    (hN : Geometry.Wedge.conjugate (DoubleCone.Vh h) (Edge.localAlg R DoubleCone.cone) ≤
      Modular.Bisognano.right R)
    (Λ : Type) (Y : JointField 2 (GNS.space R) Λ) (σ : Λ)
    (S : JointField.TensorLabel 2 Λ) (V : JointDistribution 2 Λ)
    (hY : IsTensorField Y σ S Δ V) (hm : ∀ v, Y.scalarVector σ v = GNS.vector R v)
    (hl : LocallyRealAffiliated Y S (Edge.localAlg R)) (s : FieldIdentity.Candidate Y S) :
    ∃! c : ℂ, FieldIdentity.Detects h s.points (RealTime.bT D M) c := by
  obtain ⟨u, hu, _⟩ := radial_limit_of_inclusion h p ha hN hY hm hl s
  exact hu.detects h p ha (RealTime.Candidate.candidate_law h hY hm s) D M

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
