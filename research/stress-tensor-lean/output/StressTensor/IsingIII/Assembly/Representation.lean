module

public import StressTensor.IsingIII.Assembly.Continuation

/-! The magnetic space, its net and the joint distribution can be fixed
before the choice of the positive lattice realization. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Assembly

open QFTInfra.WightmanAxiom (JointField JointDistribution WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (Label stressLabel Realizes UniqueLocalTensor ExtendsStress IsContinuation SeparatedKernel)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.OperatorProduct
  (ForEveryBackground UniformLimit)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.PrimaryField
  (NoHigherSpin)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Generation
  (GeneratesEvenTheory)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward (LocalLabels)
open UniqueCFT UniqueCFT.GNS.Spectrum

/-- All predicates refer to the original magnetic Hilbert space and net.
The last clause lets other identities choose the analytic continuation. -/
structure FieldWitness (R : WightmanFamily 2) (Δ : ℝ) (T : StressInsertion) (C : ℝ)
    (J : JointField 2 (GNS.space R) Label) (W : JointDistribution 2 Label) : Prop where
  realizes : Realizes R Δ T.kernel J W (Edge.localAlg R)
  unique : UniqueLocalTensor J (Edge.localAlg R) Δ
  ope : ForEveryBackground J Δ C
  currents : NoHigherSpin J Δ
  generation : ∃ Γ : GNS.space R ≃ₗᵢ[ℂ] GNS.space R, GeneratesEvenTheory J Γ (Edge.localAlg R)
  original : ExtendsStress J J none stressLabel W
  localLabels : ∀ n (l : Fin n → Label), LocalLabels J (Edge.localAlg R) l
  uniform : ∀ {Λ : Type} {Y : JointField 2 (GNS.space R) Λ}
    {σ : Λ} {τ : JointField.TensorLabel 2 Λ} {V : JointDistribution 2 Λ},
    ExtendsStress J Y σ τ V → ∀ {K : SeparatedKernel Λ},
      IsContinuation V K → UniformLimit Δ C K σ τ

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}

#check @joint
#check @ope_of_continuation
#check @RealTime.source
#check @RealTime.Unit.model

theorem fields {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest}
    {a : ℕ → ℝ} {ha : IsVanishingMesh a}
    (D : RealTime.Source h p ha) (M : RealTime.Unit.Model μ R p)
    {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    FieldWitness R Δ T C (D.joint M) (D.wightman M) := by
  obtain ⟨hr, hu, ho, hp, hg⟩ := joint D M hℓ hT
  obtain ⟨he, hl⟩ := Tilt.original_extension D M hℓ hT
  refine ⟨hr, hu, ho, hp, hg, he, hl, ?_⟩
  intro Λ Y σ τ V hY K hK
  exact ope_of_continuation D M hℓ hT hY hK

/-- One pair of fields and distributions works simultaneously for all
positive calibrations of the fixed magnetic limit. -/
theorem common_fields (h : IsMagneticCFTLimit ν z μ R Δ) :
    ∃ (J : JointField 2 (GNS.space R) Label) (W : JointDistribution 2 Label),
      ∀ {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ},
        (0 < ℓ.1 ∧ 0 < ℓ.2) → IsStressEnergyTensor ν z μ Δ ℓ T C → FieldWitness R Δ T C J W := by
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨a, _, ha, ht⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ) < 1)
  let D := RealTime.source h p (a := a) ⟨fun n => (ha n).1, ht⟩
  let M := RealTime.Unit.model h p
  exact ⟨D.joint M, D.wightman M, fun hℓ hT => fields D M hℓ hT⟩

#check @fields
#print axioms fields
#check @common_fields
#print axioms common_fields

end StressTensor.IsingIII.Assembly
end
