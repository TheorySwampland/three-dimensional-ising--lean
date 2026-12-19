module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Dilation.Weight
public import StressTensor.IsingIII.FieldIdentity.Symmetry

/-! A joint dilation on the original magnetic words is unique. Thus
the existential choice of a preserving unitary for each positive scale
already gives the specific one used by the radial contraction. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open QFTInfra.Foundation UniqueCFT
open QFTInfra.WightmanAxiom (WightmanFamily JointField)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {Λ : Type*} {J : JointField 2 (GNS.space R) Λ}
    {σ : Λ} {S : JointField.TensorLabel 2 Λ} {U : GNS.space R ≃ₗᵢ[ℂ] GNS.space R} {r : ℝ}

variable (h : IsMagneticCFTLimit ν z η R Δ)

/-- It suffices to fix the vacuum and to act correctly on the scalar
letter. No compatibility between choices at different scales is needed. -/
theorem dilation_eq (hm : ∀ v : List RealTest,
      J.vector (v.map fun f => (σ, JointField.complexify f)) = GNS.vector R v)
    (hv : U J.vacuum.val = J.vacuum.val) (hd : J.Scales U r Δ σ) :
    U = Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r := by
  apply FieldIdentity.unitary_of_words
  intro v
  refine (FieldIdentity.magnetic_action hm U hv (Diamond.scaleTest Δ (Real.log r))
    (scale_letter hd) v).trans ?_
  exact (Diamond.scaleGroup_vector h.2.1.reconstruction h.2.2.1.1 (Real.log r) v).symm

theorem fixed_dilations (hm : ∀ v : List RealTest,
      J.vector (v.map fun f => (σ, JointField.complexify f)) = GNS.vector R v)
    (hs : ∀ r : ℝ, 0 < r → ∃ U : GNS.space R ≃ₗᵢ[ℂ] GNS.space R,
      J.Preserves U ∧ J.Scales U r Δ σ ∧ ∀ i j, J.Scales U r 3 (S i j)) (r : ℝ) (hr : 0 < r) :
    J.Preserves (Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r) ∧
    J.Scales (Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r) r Δ σ ∧
    ∀ i j, J.Scales (Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r) r 3 (S i j) := by
  obtain ⟨U, hu, hd, ht⟩ := hs r hr
  rw [← dilation_eq h hm hu.vacuum hd]
  exact ⟨hu, hd, ht⟩

theorem scales_actual (hm : ∀ v : List RealTest,
      J.vector (v.map fun f => (σ, JointField.complexify f)) = GNS.vector R v)
    (hs : ∀ r : ℝ, 0 < r → ∃ U : GNS.space R ≃ₗᵢ[ℂ] GNS.space R,
      J.Preserves U ∧ J.Scales U r Δ σ ∧ ∀ i j, J.Scales U r 3 (S i j)) :
    ∀ i j, ∀ r : ℝ, 0 < r →
      J.Scales (Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r) r 3 (S i j) :=
  fun i j r hr => (fixed_dilations h hm hs r hr).2.2 i j

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
