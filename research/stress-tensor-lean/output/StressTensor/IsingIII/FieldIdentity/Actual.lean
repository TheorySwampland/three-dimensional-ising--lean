module

public import StressTensor.IsingIII.FieldIdentity.Realization
public import StressTensor.IsingIII.RealTime.Main
public import StressTensor.IsingIII.DoubleCone.Main

/-! # The actual stress in the original local magnetic net -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.FieldIdentity

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (Realizes)
open StressTensor.IsingIII.RealTime (Source)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}

/-- The source, the magnetic realization and the local algebra are fixed
throughout the reconstruction, including both graph affiliations. -/
theorem realizes (D : Source h p ha) (M : RealTime.Unit.Model μ R p)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    Realizes R Δ T.kernel (D.joint M) (D.wightman M) (Edge.localAlg R) :=
  realizes_of_affiliation D M hℓ hT (D.tensor_field M hℓ hT)
    (DoubleCone.locally_affiliated D M hℓ hT) (DoubleCone.tensor_affiliation D M hℓ hT)

end StressTensor.IsingIII.FieldIdentity
