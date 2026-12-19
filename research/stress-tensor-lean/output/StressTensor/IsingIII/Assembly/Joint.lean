module

public import StressTensor.IsingIII.FieldIdentity.Uniqueness
public import StressTensor.IsingIII.Generation.Main
public import StressTensor.IsingIII.OPE.Buffered.Observation.Limit
public import StressTensor.IsingIII.PrimaryField.Local

/-! Real-time conclusions on a single magnetic representation. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Assembly

open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (Realizes UniqueLocalTensor)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.OperatorProduct
  (ForEveryBackground)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.PrimaryField
  (NoHigherSpin)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Generation
  (GeneratesEvenTheory)
open UniqueCFT UniqueCFT.GNS.Spectrum

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest}
    {a : ℕ → ℝ} {ha : IsVanishingMesh a}
    (D : RealTime.Source h p ha) (M : RealTime.Unit.Model μ R p)

#check @FieldIdentity.realizes
#check @FieldIdentity.unique
#check @OPE.Buffered.Observation.for_every_background
#check @PrimaryField.no_higher_spin
#check @Generation.theory

/-- The same joint field realizes the prescribed lattice kernel, determines
the local tensor line, recovers the stress in every magnetic pair expansion,
excludes higher-spin currents and generates the even theory. -/
theorem joint (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    Realizes R Δ T.kernel (D.joint M) (D.wightman M) (Edge.localAlg R) ∧
    UniqueLocalTensor (D.joint M) (Edge.localAlg R) Δ ∧
    ForEveryBackground (D.joint M) Δ C ∧
    NoHigherSpin (D.joint M) Δ ∧
    ∃ Γ : GNS.space R ≃ₗᵢ[ℂ] GNS.space R, GeneratesEvenTheory (D.joint M) Γ (Edge.localAlg R) :=
  ⟨FieldIdentity.realizes D M hℓ hT, FieldIdentity.unique D M,
    OPE.Buffered.Observation.for_every_background D M hℓ hT,
    PrimaryField.no_higher_spin h (D.joint M) (D.scalar_original M),
    Generation.Parity.flip h, Generation.theory D M hℓ hT⟩

#check @joint
#print axioms joint

end StressTensor.IsingIII.Assembly
end
