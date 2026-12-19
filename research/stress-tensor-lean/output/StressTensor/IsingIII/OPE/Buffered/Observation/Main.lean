module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.OperatorProduct.Definition
import StressTensor.IsingIII.FieldIdentity.Actual
import StressTensor.IsingIII.OPE.Buffered.Observation.Limit

/-! The angular magnetic operator product for arbitrary joint fields
on the magnetic Hilbert space. The same realization supplies the
magnetic field, its local net and the normalized stress operator. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.OperatorProduct

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open StressTensor.IsingIII.FieldIdentity (realizes)
open StressTensor.IsingIII.OPE.Buffered.Observation (for_every_background)

/-- One realization has the stress expansion in every allowed joint
extension. Each extension uses a single analytic continuation on all
separated configurations, including configurations with equal times. -/
theorem exists_joint_stress_ope (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (J : JointField 2 H Label) (W : JointDistribution 2 Label)
      (M : Set (Point 2) → VonNeumannAlgebra H),
      Realizes R Δ T.kernel J W M ∧ ForEveryBackground J Δ C := by
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨mesh,_,hmesh,hlim⟩ := exists_seq_strictAnti_tendsto' hC
  let D := StressTensor.IsingIII.RealTime.source h p (a := mesh) ⟨fun k => (hmesh k).1,hlim⟩
  let M := StressTensor.IsingIII.RealTime.Unit.model h p
  refine ⟨UniqueCFT.GNS.space R, inferInstance, inferInstance, inferInstance,
    D.joint M, D.wightman M, UniqueCFT.GNS.Spectrum.Edge.localAlg R, ?_, ?_⟩
  · exact realizes D M ⟨hD,hF⟩ hT
  exact for_every_background D M ⟨hD,hF⟩ hT

set_option pp.proofs true in
#check @exists_joint_stress_ope
#print axioms exists_joint_stress_ope

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.OperatorProduct
