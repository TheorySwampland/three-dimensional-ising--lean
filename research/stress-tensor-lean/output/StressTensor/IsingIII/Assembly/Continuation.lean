module

public import StressTensor.IsingIII.Assembly.Joint
public import StressTensor.IsingIII.Tilt.Original.Main
import StressTensor.IsingIII.OPE.Buffered.Tube.WardCut

/-! The pair expansion holds for any continuation of an extension. In
particular the continuation can be selected by the stress flux law. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Assembly

open QFTInfra.WightmanAxiom (JointField JointDistribution WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (Label stressLabel ExtendsStress IsContinuation SeparatedKernel)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.OperatorProduct
  (UniformLimit)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward (LocalLabels)
open UniqueCFT UniqueCFT.GNS.Spectrum

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest}
    {a : ℕ → ℝ} {ha : IsVanishingMesh a}
    (D : RealTime.Source h p ha) (M : RealTime.Unit.Model μ R p)

#check @OPE.Buffered.Observation.uniform_limit
#check @OPE.Buffered.Tube.reads_of_continuation
#check @Tilt.original_extension

/-- No choice of a second kernel is needed to read the magnetic pair. -/
theorem ope_of_continuation (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    {Λ : Type*} {Y : JointField 2 (GNS.space R) Λ}
    {σ : Λ} {τ : JointField.TensorLabel 2 Λ} {V : JointDistribution 2 Λ}
    (hY : ExtendsStress (D.joint M) Y σ τ V)
    {K : SeparatedKernel Λ} (hK : IsContinuation V K) :
    UniformLimit Δ C K σ τ :=
  OPE.Buffered.Observation.uniform_limit D M hY hK
    (OPE.Buffered.Tube.reads_of_continuation hY.spectral hK) hℓ hT

/-- The original field supplies an admissible background for all its
words. The same continuation works for every one of those words. -/
theorem original_background (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    ExtendsStress (D.joint M) (D.joint M) none stressLabel (D.wightman M) ∧
    (∀ n (l : Fin n → Label), LocalLabels (D.joint M) (Edge.localAlg R) l) ∧
    ∃ K : SeparatedKernel Label, IsContinuation (D.wightman M) K ∧
      UniformLimit Δ C K none stressLabel := by
  obtain ⟨he, hl⟩ := Tilt.original_extension D M hℓ hT
  exact ⟨he, hl, OPE.Buffered.Observation.for_every_background D M hℓ hT
    Label (D.joint M) none stressLabel (D.wightman M) he⟩

#check @ope_of_continuation
#print axioms ope_of_continuation
#check @original_background
#print axioms original_background

end StressTensor.IsingIII.Assembly
end
