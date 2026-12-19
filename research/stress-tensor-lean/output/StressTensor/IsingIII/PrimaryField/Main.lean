module

public import StressTensor.IsingIII.FieldIdentity.Actual
public import StressTensor.IsingIII.PrimaryField.Local
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.PrimaryField.Definition

/-! The original magnetic representation carries the prescribed stress
and excludes every local primary of spin at least three at dimension
one above its spin. The comparison allows arbitrary joint domains. -/

@[expose] public section
noncomputable section

namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.PrimaryField

open QFTInfra.Foundation QFTInfra.WightmanAxiom

theorem exists_no_higher_spin_currents (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (J : JointField 2 H Label) (W : JointDistribution 2 Label)
      (M : Set (Point 2) → VonNeumannAlgebra H),
      Realizes R Δ T.kernel J W M ∧ NoHigherSpin J Δ := by
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨a,_,ha,ht⟩ := exists_seq_strictAnti_tendsto' hC
  let D := StressTensor.IsingIII.RealTime.source h p (a := a) ⟨fun i => (ha i).1,ht⟩
  let U := StressTensor.IsingIII.RealTime.Unit.model h p
  exact ⟨UniqueCFT.GNS.space R, inferInstance, inferInstance, inferInstance,
    D.joint U, D.wightman U, UniqueCFT.GNS.Spectrum.Edge.localAlg R,
    StressTensor.IsingIII.FieldIdentity.realizes D U ⟨hD,hF⟩ hT,
    StressTensor.IsingIII.PrimaryField.no_higher_spin h (D.joint U) (D.scalar_original U)⟩

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.PrimaryField
end

set_option pp.proofs true

#check @QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.PrimaryField.exists_no_higher_spin_currents
#print axioms QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.PrimaryField.exists_no_higher_spin_currents
