module

public import StressTensor.IsingIII.FieldIdentity.Bridge
public import StressTensor.IsingIII.FieldIdentity.Reference
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Field.Detection
public import StressTensor.IsingIII.RealTime.Joint.Continuation
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition

/-! # The intrinsic tensor comparison on the reference Hilbert space -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.FieldIdentity

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport IsAffiliated)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RealTime
open StressTensor.IsingIII.RealTime.Oscillation (complexify)
open scoped SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    {Λ : Type*} {J : JointField 2 (GNS.space R) Λ} {S : JointField.TensorLabel 2 Λ}

variable (D : Source h p ha) (M : RealTime.Unit.Model μ R p)

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (IsTensorField LocallyAffiliated Realizes TensorAffiliation UniqueLocalTensor)

theorem unique_of_inclusion
    (hN : Geometry.Wedge.conjugate (DoubleCone.Vh h) (Edge.localAlg R DoubleCone.cone) ≤
      Modular.Bisognano.right R) :
    UniqueLocalTensor (D.joint M) (Edge.localAlg R) Δ :=
  uniqueLocalTensor D M (RadialSpin.Intrinsic.detects_of_inclusion D M hN)

/-- All six fields refer to one joint Wightman distribution, Hilbert
space and original magnetic net. -/
theorem realizes_of_affiliation {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hF : IsTensorField (D.joint M) none stressLabel Δ (D.wightman M))
    (hc : LocallyAffiliated (D.joint M) stressLabel (Edge.localAlg R))
    (ht : TensorAffiliation (D.joint M) (Edge.localAlg R)) :
    Realizes R Δ T.kernel (D.joint M) (D.wightman M) (Edge.localAlg R) where
  magnetic := D.magnetic_representation M
  field := hF
  continuation := D.continuation M hℓ hT
  nonzero := original_nonzero D M
  component := hc
  tensor := ht

end StressTensor.IsingIII.FieldIdentity
