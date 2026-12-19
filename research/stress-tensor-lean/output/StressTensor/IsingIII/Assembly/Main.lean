module

public import StressTensor.IsingIII.Assembly.Action
import UniqueCFT.Model.Reconstruction

/-! The joint stress theorem for a critical state and its unconditional
existence. Only the two positive template units are quantified uniquely. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Assembly

open QFTInfra.WightmanAxiom (JointField JointDistribution WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (Label stressLabel IsContinuation SeparatedKernel)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.OperatorProduct
  (UniformLimit)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward (ActsOnLocalFields)
open UniqueCFT UniqueCFT.GNS.Spectrum

#check @assembled
#check @lattice
#check @magnetic_limit
#check @UniqueCFT.critical_state_nonempty

/-- For any magnetic limit choose the joint field, its distribution and
its continuation on the magnetic space. The two lattice units are unique
even among all positive realizations without the field conclusions. -/
theorem from_limit {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} (h : IsMagneticCFTLimit ν z μ R Δ) :
    ∃ (J : JointField 2 (GNS.space R) Label) (W : JointDistribution 2 Label)
      (K : SeparatedKernel Label),
      IsContinuation W K ∧ ActsOnLocalFields J (Edge.localAlg R) Δ ∧
      ∃! ℓ : ℝ × ℝ, ∃ (T : StressInsertion) (C : ℝ),
        LatticeWitness ν z μ Δ ℓ T C ∧ FieldWitness R Δ T C J W ∧
        UniformLimit Δ C K none stressLabel ∧ ReadsLattice K T ∧ CommonAction R Δ C J K := by
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨a, _, ha, ht⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ) < 1)
  let D := RealTime.source h p (a := a) ⟨fun n => (ha n).1, ht⟩
  let M := RealTime.Unit.model h p
  obtain ⟨ℓ, ⟨T, C, hL⟩, hu⟩ := lattice h
  obtain ⟨_, hF, hw, K, hk, ho, hr, hc⟩ := assembled D M hL.units hL.positive hL.stress
  refine ⟨D.joint M, D.wightman M, K, hk, hw, ℓ, ⟨T, C, hL, hF, ho, hr, hc⟩, ?_⟩
  rintro r ⟨U, B, hU, _⟩
  exact hu r ⟨U, B, hU⟩

/-- A single critical state supplies all the witnesses. In particular
the Wick decomposition, the magnetic pair limit and the local Ward law
use the same stress insertion in the original magnetic representation. -/
theorem from_critical (ν : CriticalState) :
    ∃ (z : ℝ → NormalizationFactor) (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ)
      (J : JointField 2 (GNS.space R) Label) (W : JointDistribution 2 Label)
      (K : SeparatedKernel Label),
      IsMagneticCFTLimit ν z μ R Δ ∧ IsContinuation W K ∧ ActsOnLocalFields J (Edge.localAlg R) Δ ∧
      ∃! ℓ : ℝ × ℝ, ∃ (T : StressInsertion) (C : ℝ),
        LatticeWitness ν z μ Δ ℓ T C ∧ FieldWitness R Δ T C J W ∧
        UniformLimit Δ C K none stressLabel ∧ ReadsLattice K T ∧ CommonAction R Δ C J K := by
  obtain ⟨z, μ, R, Δ, h⟩ := magnetic_limit ν
  obtain ⟨J, W, K, hrest⟩ := from_limit h
  exact ⟨z, μ, R, Δ, J, W, K, h, hrest⟩

/-- The joint conclusion is inhabited with no input hypotheses. -/
theorem exists_critical :
    ∃ (ν : CriticalState) (z : ℝ → NormalizationFactor) (μ : FieldLaw)
      (R : WightmanFamily 2) (Δ : ℝ) (J : JointField 2 (GNS.space R) Label)
      (W : JointDistribution 2 Label) (K : SeparatedKernel Label),
      IsMagneticCFTLimit ν z μ R Δ ∧ IsContinuation W K ∧ ActsOnLocalFields J (Edge.localAlg R) Δ ∧
      ∃! ℓ : ℝ × ℝ, ∃ (T : StressInsertion) (C : ℝ),
        LatticeWitness ν z μ Δ ℓ T C ∧ FieldWitness R Δ T C J W ∧
        UniformLimit Δ C K none stressLabel ∧ ReadsLattice K T ∧ CommonAction R Δ C J K := by
  obtain ⟨ν⟩ := UniqueCFT.critical_state_nonempty
  exact ⟨ν, from_critical ν⟩

#check @from_limit
#print axioms from_limit
#check @from_critical
#print axioms from_critical
#check @exists_critical
#print axioms exists_critical

end StressTensor.IsingIII.Assembly
end
