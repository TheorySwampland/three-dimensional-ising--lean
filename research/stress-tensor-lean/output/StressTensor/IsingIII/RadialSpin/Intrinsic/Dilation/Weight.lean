module

public import UniqueCFT.Conformal.Diamond.DilationAction
public import QFTInfra.WightmanAxiom.CovariantTensor
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition
import Mathlib.Tactic.NormNum

/-! The scalar slot of a joint dilation acts on the original real
magnetic tests by exactly the same density as the magnetic scale group. -/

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

theorem scale_complexify (hr : 0 < r) (d : ℝ) (f : RealTest) (x : Point 2) :
    JointField.complexify (Diamond.scaleTest d (Real.log r) f) x =
      ((r ^ (d - ((2 : ℕ) + 1 : ℝ)) : ℝ) : ℂ) * JointField.complexify f (r⁻¹ • x) := by
  change (Diamond.scaleTest d (Real.log r) f x : ℂ) =
    ((r ^ (d - ((2 : ℕ) + 1 : ℝ)) : ℝ) : ℂ) * (f (r⁻¹ • x) : ℂ)
  rw [Diamond.scaleTest_apply, Real.exp_neg, Real.exp_log hr, Real.rpow_def_of_pos hr,
    Complex.ofReal_mul]
  norm_num

theorem scale_letter (hs : J.Scales U r Δ σ) (f : RealTest) (x y : J.domain)
    (he : U x.val = y.val) :
    U (J.act σ (JointField.complexify f) x).val =
      (J.act σ (JointField.complexify (Diamond.scaleTest Δ (Real.log r) f)) y).val :=
  hs.2 _ _ (scale_complexify hs.1 Δ f) x y he

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
