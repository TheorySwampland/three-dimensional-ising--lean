module

public import StressTensor.IsingIII.RealTime.Marked.Scale
public import StressTensor.IsingIII.RealTime.Joint.Window

/-! The joint field on the original magnetic Hilbert space.
All spacetime symmetries are implemented by the magnetic unitaries.
The choice of source and change of units precede any positive stress
calibration. No operator bound or locality condition enters as data. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped InnerProductSpace ComplexConjugate SchwartzMap
open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}

open QFTInfra.Foundation.Minkowski (IsProperOrthochronous)
open QFTInfra.WightmanAxiom (IsAffiliated)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (IsTensorField IsMagneticRepresentation Continues)

variable {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}

namespace Source

variable (D : Source h p ha) (M : Unit.Model μ R p)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)

include hℓ hT

theorem joint_lorentz (L : Tensor) (hL : IsProperOrthochronous L) :
    (D.joint M).Preserves (Motion.lorentz R hL).U ∧
      (D.joint M).TransformsScalar (Motion.lorentz R hL).U L none ∧
      (D.joint M).TransformsTensor (Motion.lorentz R hL).U L stressLabel :=
  Transport.physical_lorentz D M L hL (Marked.lorentz_moments D M hℓ hT L hL)

theorem joint_scale (r : ℝ) (hr : 0 < r) :
    (D.joint M).Preserves (Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r) ∧
      (D.joint M).Scales (Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r) r Δ none ∧
      ∀ i j, (D.joint M).Scales (Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r)
        r 3 (stressLabel i j) :=
  Transport.physical_scale D M r hr (Marked.scale_moments D M hℓ hT r hr)

/-- The physical scalar and all nine tensor components have a single
invariant smooth domain and a single joint distribution. -/
theorem tensor_field :
    IsTensorField (D.joint M) none stressLabel Δ (D.wightman M) where
  regular := D.joint_regular M
  locality := D.joint_local M
  represents := D.joint_represents M
  spectral := D.joint_spectral M
  scalar := rfl
  tensor _ _ := rfl
  conservation := D.joint_conservation M
  translation v := ⟨GNS.translationUnitary R v, D.joint_preserves M v,
    D.joint_translates M v none, fun i j => D.joint_translates M v (stressLabel i j)⟩
  lorentz L hL := ⟨_, D.joint_lorentz M hℓ hT L hL⟩
  dilation r hr := ⟨_, D.joint_scale M hℓ hT r hr⟩

end Source

/-- The three reconstruction properties on the original magnetic space,
with the actual vacuum, magnetic words, graph bounds and wedge graph
affiliation for joint complex windows. -/
theorem reconstruction (h : IsMagneticCFTLimit ν z μ R Δ)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    ∃ (J : JointField 2 (GNS.space R) Label) (W : JointDistribution 2 Label),
      IsMagneticRepresentation R J W (Edge.localAlg R) ∧
      IsTensorField J none stressLabel Δ W ∧ Continues W T.kernel ∧
      J.domain = domain R ∧ J.vacuum.val = GNS.vacuum R ∧
      (∀ v, J.scalarVector none v = GNS.vector R v) ∧
      (∀ (l : Label) (k : ℕ), ∃ B : ℝ, 0 ≤ B ∧
        ∀ (f : 𝓢(Point 2, ℂ)) (x : J.domain), graphNorm k (J.act l f x).val ≤
          B * Oscillation.testSize (k+5) f * graphNorm (k+3) x.val) ∧
      ∀ (F : Index → 𝓢(Point 2, ℂ)) (e : Circle) (b : Point 2),
        (∀ i, HasCompactSupport ⇑(F i) ∧ tsupport ⇑(F i) ⊆ Schur.region e b) →
        IsAffiliated (J.smearTensor stressLabel F) (Edge.localAlg R (Schur.region e b)) := by
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨a,_,ha,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let D := source h p (a := a) ⟨ha,ht⟩
  let M := Unit.model h p
  exact ⟨D.joint M,D.wightman M,D.magnetic_representation M,D.tensor_field M hℓ hT,
    D.continuation M hℓ hT,D.joint_domain M,D.joint_vacuum M,D.scalar_original M,
    fun l k => ⟨(D.letter M l).constant k,(D.letter M l).constant_nonneg k,
      fun f x => D.joint_loss M l f x k⟩,D.smear_affiliated M⟩

end StressTensor.IsingIII.RealTime
end

set_option pp.proofs true

#check @StressTensor.IsingIII.RealTime.Source.joint_lorentz
#check @StressTensor.IsingIII.RealTime.Source.joint_scale
#check @StressTensor.IsingIII.RealTime.Source.tensor_field
#check @StressTensor.IsingIII.RealTime.Source.magnetic_representation
#check @StressTensor.IsingIII.RealTime.Source.continuation
#check @StressTensor.IsingIII.RealTime.reconstruction

#print axioms StressTensor.IsingIII.RealTime.Source.joint_lorentz
#print axioms StressTensor.IsingIII.RealTime.Source.joint_scale
#print axioms StressTensor.IsingIII.RealTime.Source.tensor_field
#print axioms StressTensor.IsingIII.RealTime.Source.magnetic_representation
#print axioms StressTensor.IsingIII.RealTime.Source.continuation
#print axioms StressTensor.IsingIII.RealTime.reconstruction
