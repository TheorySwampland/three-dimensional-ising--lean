module

public import StressTensor.IsingIII.Assembly.Realization
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward.Definition
import StressTensor.IsingIII.WardCharge.Observable.Local.Main

/-! The same ten motions govern every extension. In each extension a
single kernel carries both the angular pair limit and the stress flux. -/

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
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward
  (ActsOnLocalFields IsGeometric HasWordAction Response HasGeometricResponse HasFluxLaw)
open UniqueCFT UniqueCFT.GNS.Spectrum

/-- Choose the motions before extending the field. The final two clauses
use those motions and the designated original kernel for the original words. -/
def CommonAction (R : WightmanFamily 2) (Δ C : ℝ)
    (J : JointField 2 (GNS.space R) Label) (K : SeparatedKernel Label) : Prop :=
  ∃ U : Fin 10 → ℝ → GNS.space R →L[ℂ] GNS.space R, IsGeometric J Δ U ∧
    (∀ (Λ : Type) (Y : JointField 2 (GNS.space R) Λ) (σ : Λ)
      (τ : JointField.TensorLabel 2 Λ) (V : JointDistribution 2 Λ), ExtendsStress J Y σ τ V →
      HasWordAction Y (Edge.localAlg R) U ∧
      ∃ (L : SeparatedKernel Λ) (δ : Response Λ), IsContinuation V L ∧
        UniformLimit Δ C L σ τ ∧ HasGeometricResponse Y (Edge.localAlg R) U L δ ∧
        HasFluxLaw Y (Edge.localAlg R) τ L δ) ∧
    HasWordAction J (Edge.localAlg R) U ∧
    ∃ δ : Response Label, HasGeometricResponse J (Edge.localAlg R) U K δ ∧
      HasFluxLaw J (Edge.localAlg R) stressLabel K δ

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest}
    {a : ℕ → ℝ} {ha : IsVanishingMesh a}
    (D : RealTime.Source h p ha) (M : RealTime.Unit.Model μ R p)

#check @WardCharge.Observable.Local.acts
#check @fields
#check @lattice_of_stress
#check @separated_reading

/-- All conclusions hold for the given source, model and positive lattice
stress. The continuation obtained from Ward also reads the lattice tensor. -/
theorem assembled (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hC : 0 < C)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    LatticeWitness ν z μ Δ ℓ T C ∧ FieldWitness R Δ T C (D.joint M) (D.wightman M) ∧
    ActsOnLocalFields (D.joint M) (Edge.localAlg R) Δ ∧
    ∃ K : SeparatedKernel Label, IsContinuation (D.wightman M) K ∧
      UniformLimit Δ C K none stressLabel ∧ ReadsLattice K T ∧
      CommonAction R Δ C (D.joint M) K := by
  have hL := lattice_of_stress h hℓ hC hT
  have hF := fields D M hℓ hT
  have hW := WardCharge.Observable.Local.acts D M hℓ hC hT
  refine ⟨hL, hF, hW, ?_⟩
  obtain ⟨U, hu, act⟩ := hW
  obtain ⟨word, K, δ, hk, hg, hf⟩ :=
    act Label (D.joint M) none stressLabel (D.wightman M) hF.original
  refine ⟨K, hk, hF.uniform hF.original hk, ?_, U, hu, ?_, word, δ, hg, hf⟩
  · exact fun i j e x y hs => separated_reading hL hF hk i j e x y hs
  intro Λ Y σ τ V he
  obtain ⟨hw, L, δ', hl, hg', hf'⟩ := act Λ Y σ τ V he
  exact ⟨hw, L, δ', hl, hF.uniform he hl, hg', hf'⟩

#check @assembled
#print axioms assembled

end StressTensor.IsingIII.Assembly
end
