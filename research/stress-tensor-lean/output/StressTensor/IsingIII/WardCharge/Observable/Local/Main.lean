module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward.Definition
public import StressTensor.IsingIII.WardCharge.Observable.Local.Joint
public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Geometric
import StressTensor.IsingIII.FieldIdentity.Actual

/-! The conformal action for every local joint extension of the original
magnetic representation. The groups are chosen before the extension.
Each continuation has one collection of responses for all cuts and all
admissible regions. -/

@[expose] public section
namespace StressTensor.IsingIII.WardCharge.Observable.Local

open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward (ActsOnLocalFields)
open UniqueCFT UniqueCFT.GNS.Spectrum
open StressTensor.IsingIII.OPE.Buffered.Tube (extension_continuation hasVectorBoundary)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {mesh : ℕ → ℝ} {p : NormalizationTest}
    {h : IsMagneticCFTLimit ν z μ R Δ} {ha : IsVanishingMesh mesh}
    {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}

/-- The given source, tensor and local net can be reused unchanged in
a joint realization of all the real-time statements. -/
theorem acts (D : RealTime.Source h p ha) (M : RealTime.Unit.Model μ R p)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    ActsOnLocalFields (D.joint M) (Edge.localAlg R) Δ := by
  obtain ⟨U,hU⟩ := exists_groups h
  refine ⟨fun k => (U k).U, isGeometric_of_groups (funext (D.scalar_original M)) hU,?_⟩
  intro Λ Y σ τ V hY
  obtain ⟨K,hK,hr⟩ := extension_continuation hY
  have hreg := Insertion.regular hY.represents hK (MagneticFlow.extension_conserved D M hY)
  exact ⟨word_action D M hℓ hC hT hY hK hr hU,K,Flux.response K τ,hK,
    Flux.hasGeometricResponse hK hreg
      ⟨_,hasVectorBoundary hY.regular hY.represents hY.spectral,
        cut_action D M hℓ hC hT hY hK hr hU⟩,
    Flux.hasFluxLaw Y (Edge.localAlg R) hreg⟩

end StressTensor.IsingIII.WardCharge.Observable.Local

namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open StressTensor.IsingIII.FieldIdentity (realizes)
open StressTensor.IsingIII.WardCharge.Observable.Local (acts)

/-- On the magnetic Hilbert space the same normalized stress gives
the geometric Ward action on every allowed local joint field. -/
theorem exists_local_conformal_ward (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (J : JointField 2 H Label) (W : JointDistribution 2 Label)
      (M : Set (Point 2) → VonNeumannAlgebra H),
      Realizes R Δ T.kernel J W M ∧ ActsOnLocalFields J M Δ := by
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨mesh,_,hmesh,hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let D := StressTensor.IsingIII.RealTime.source h p (a := mesh) ⟨hmesh,hlim⟩
  let M := StressTensor.IsingIII.RealTime.Unit.model h p
  exact ⟨UniqueCFT.GNS.space R,inferInstance,inferInstance,inferInstance,
    D.joint M,D.wightman M,UniqueCFT.GNS.Spectrum.Edge.localAlg R,
    realizes D M ⟨hD,hF⟩ hT,acts D M ⟨hD,hF⟩ hC hT⟩

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward
