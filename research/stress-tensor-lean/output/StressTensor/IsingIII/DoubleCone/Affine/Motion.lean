module

public import StressTensor.IsingIII.DoubleCone.Affine.Covariance

/-! Physical translations, positive dilations and proper orthochronous
Lorentz motions of both magnetic and stress graphs in any open region. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Geometry.Wedge (conjugate)
open FieldIdentity
open RealTime (Source)
open RealTime.Schur (SymmetricGraph)
open scoped InnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ} {p : NormalizationTest}
    {hσ : IsMagneticCFTLimit ν z μ R Δ} {ha : IsVanishingMesh a}
    {V : GNS.space R ≃ₗᵢ[ℂ] GNS.space R}

variable {O P Q : Set (Point 2)} {D : Source hσ p ha} {M : RealTime.Unit.Model μ R p}

open QFTInfra.Foundation.Minkowski (IsProperOrthochronous metricAdjoint)
open QFTInfra.WightmanAxiom (JointField)
open RealTime (Index Smooth coordinate)
open RealTime.Oscillation (complexify)
open scoped SchwartzMap ContDiff

namespace Affine

variable {c : Chart O P} {L J : Tensor} {x : GNS.space R}

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (stressLabel)

variable {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}
    (D : Source hσ p ha) (M : RealTime.Unit.Model μ R p)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (ho : IsOpen O) (hn : O.Nonempty)

theorem translation_covariant (b : Point 2) :
    Covariant D M (Chart.shift ho hn b) (GNS.translationUnitary R b) 1 := by
  let c := Chart.shift ho hn b
  apply covariant_one
  intro f x hx i j
  let g := complexify (c.scalar 1 one_pos f).val
  have hg (y : Point 2) : g y = complexify f.val (y - b) :=
    congrArg Complex.ofReal (c.test_apply f y)
  exact D.joint_translates M b (stressLabel i j) (complexify f.val) g hg ⟨x,hx⟩
    ⟨_, ((D.joint_preserves M b).domain x).mpr hx⟩ rfl

def translation (b : Point 2) : Transfer D M O ((fun x => x + b) '' O) :=
  implement (Chart.shift ho hn b) 1 1 (mul_one _) (mul_one _)
    (GNS.translationUnitary R b) (GNS.shift b) 1 one_pos
    (fun f y => by rw [one_mul]; rfl) (GNS.translation_vector R b)
    (translation_covariant D M ho hn b)

theorem translation_unitary (b : Point 2) :
    (translation D M ho hn b).U = GNS.translationUnitary R b := rfl

include hℓ hT in
theorem lorentz_covariant (L : Tensor) (hL : IsProperOrthochronous L) :
    Covariant D M (Chart.linear ho hn (StarCore.LorentzMotion.physical hL))
      (RealTime.Motion.lorentz R hL).U L := by
  let c := Chart.linear ho hn (StarCore.LorentzMotion.physical hL)
  obtain ⟨hp,_,hc⟩ := D.joint_lorentz M hℓ hT L hL
  intro f x hx i j
  let g := complexify (c.scalar 1 one_pos f).val
  have hg (y : Point 2) : g y = complexify f.val ((metricAdjoint L).mulVec y) :=
    congrArg Complex.ofReal (c.test_apply f y)
  rw [Fintype.sum_prod_type]
  exact hc (complexify f.val) g hg ⟨x,hx⟩ ⟨_, (hp.domain x).mpr hx⟩ rfl i j

def lorentz (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (L : Tensor) (hL : IsProperOrthochronous L) : Transfer D M O (L.mulVec '' O) :=
  implement (Chart.linear ho hn (StarCore.LorentzMotion.physical hL)) L (metricAdjoint L)
    (StarCore.LorentzMotion.inverse hL) (mul_eq_one_comm.mp (StarCore.LorentzMotion.inverse hL))
    (RealTime.Motion.lorentz R hL).U (RealTime.Motion.lorentz R hL).letter 1 one_pos
    (RealTime.Motion.lorentz R hL).letter_apply (RealTime.Motion.lorentz R hL).vector
    (lorentz_covariant D M hℓ hT ho hn L hL)

theorem lorentz_unitary (L : Tensor) (hL : IsProperOrthochronous L) :
    (lorentz D M ho hn hℓ hT L hL).U = (RealTime.Motion.lorentz R hL).U := rfl

include hℓ hT in
theorem dilation_covariant (r : ℝ) (hr : 0 < r) :
    Covariant D M (Chart.linear ho hn (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')))
      (Diamond.dilationUnitary hσ.2.1.reconstruction hσ.2.2.1.1 r) 1 := by
  let c := Chart.linear ho hn (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne'))
  obtain ⟨hp,_,hc⟩ := D.joint_scale M hℓ hT r hr
  apply covariant_one
  intro f x hx i j
  let g := complexify (c.scalar 1 one_pos f).val
  have hg (y : Point 2) :
      g y = (r ^ ((3 : ℝ) - (↑(2 : ℕ) + 1)) : ℝ) * complexify f.val (r⁻¹ • y) := by
    norm_num
    exact congrArg Complex.ofReal (c.test_apply f y)
  exact (hc i j).2 (complexify f.val) g hg ⟨x,hx⟩ ⟨_, (hp.domain x).mpr hx⟩ rfl

def dilation (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (r : ℝ) (hr : 0 < r) : Transfer D M O ((fun x : Point 2 => r • x) '' O) :=
  let d := RealTime.Motion.dilation hσ.2.1.reconstruction hσ.2.2.1.1 hr
  implement (Chart.linear ho hn d.physical) 1 1 (mul_one _) (mul_one _) d.U d.letter
    d.amplitude d.positive d.letter_apply d.vector (dilation_covariant D M hℓ hT ho hn r hr)

theorem dilation_unitary (r : ℝ) (hr : 0 < r) :
    (dilation D M ho hn hℓ hT r hr).U =
      Diamond.dilationUnitary hσ.2.1.reconstruction hσ.2.2.1.1 r := rfl

#check @translation_covariant
#print axioms translation_covariant
#check @translation
#print axioms translation
#check @translation_unitary
#print axioms translation_unitary
#check @lorentz_covariant
#print axioms lorentz_covariant
#check @lorentz
#print axioms lorentz
#check @lorentz_unitary
#print axioms lorentz_unitary
#check @dilation_covariant
#print axioms dilation_covariant
#check @dilation
#print axioms dilation
#check @dilation_unitary
#print axioms dilation_unitary

end Affine
end StressTensor.IsingIII.DoubleCone
end
