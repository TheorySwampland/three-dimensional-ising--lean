module

public import StressTensor.IsingIII.FieldIdentity.Actual
public import StressTensor.IsingIII.FieldIdentity.Uniqueness
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition

/-! # Existence and intrinsic uniqueness of the real-time stress tensor -/

@[expose] public section
noncomputable section

namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime

open QFTInfra.Foundation QFTInfra.WightmanAxiom

/-- The actual magnetic Hilbert space and its scalar net carry the stress
with the specified separated kernels. This very realization determines
every competing local tensor up to one real coefficient. -/
theorem exists_intrinsic_stress_tensor (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (J : JointField 2 H Label) (W : JointDistribution 2 Label)
      (M : Set (Point 2) → VonNeumannAlgebra H),
      Realizes R Δ T.kernel J W M ∧ UniqueLocalTensor J M Δ := by
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨a,_,ha,ht⟩ := exists_seq_strictAnti_tendsto' hC
  let D := StressTensor.IsingIII.RealTime.source h p (a := a) ⟨fun n => (ha n).1,ht⟩
  let M := StressTensor.IsingIII.RealTime.Unit.model h p
  exact ⟨UniqueCFT.GNS.space R, inferInstance, inferInstance, inferInstance,
    D.joint M, D.wightman M, UniqueCFT.GNS.Spectrum.Edge.localAlg R,
    StressTensor.IsingIII.FieldIdentity.realizes D M ⟨hD,hF⟩ hT,
    StressTensor.IsingIII.FieldIdentity.unique D M⟩

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
