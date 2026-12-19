module

public import StressTensor.IsingIII.DoubleCone.Affine.Motion
public import StressTensor.IsingIII.DoubleCone.Unitary.Main
public import StressTensor.IsingIII.StarCore.Motion.Main

/-! Identify the Lorentz implementations with the original rotation and
boost unitaries by equality on every magnetic word. -/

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

def rotation (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (e : Circle) : Transfer D M O (SpatialRotation.physical e '' O) :=
  lorentz D M ho hn hℓ hT (SpatialRotation.matrix e) (SpatialRotation.proper e)

theorem rotation_unitary (e : Circle) :
    (rotation D M ho hn hℓ hT e).U = SpatialRotation.unitary R e := by
  change (RealTime.Motion.lorentz R (SpatialRotation.proper e)).U = _
  apply Unitary.ext_of_total (Wick.total_words R)
  intro s
  rw [(RealTime.Motion.lorentz R (SpatialRotation.proper e)).vector, SpatialRotation.relabel R e]
  apply congrArg (GNS.vector R)
  refine List.map_congr_left fun f _ => SchwartzMap.ext fun x => ?_
  exact (SpatialRotation.letter_apply e f x).symm

def axisBoost (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (j : Fin 2) (t : ℝ) : Transfer D M O (Diamond.boostEquiv j t '' O) :=
  lorentz D M ho hn hℓ hT (Diamond.boostMatrix j t) (Diamond.boostMatrix_proper j t)

theorem axisBoost_unitary (j : Fin 2) (t : ℝ) :
    (axisBoost D M ho hn hℓ hT j t).U = boostUnitary R j t := by
  change (RealTime.Motion.lorentz R (Diamond.boostMatrix_proper j t)).U = _
  apply Unitary.ext_of_total (Wick.total_words R)
  intro s
  rw [(RealTime.Motion.lorentz R (Diamond.boostMatrix_proper j t)).vector, boostUnitary_vector]
  apply congrArg (GNS.vector R)
  refine List.map_congr_left fun f _ => SchwartzMap.ext fun x => ?_
  exact (Diamond.boostTest_adjoint j t f x).symm

def retarget (S : Transfer D M O P) (he : P = Q) : Transfer D M O Q := he ▸ S

theorem retarget_unitary (S : Transfer D M O P) (he : P = Q) :
    (retarget D M S he).U = S.U := by
  subst Q
  rfl

def directional (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (e : Circle) (t : ℝ) : Transfer D M O (StarCore.directionalBoost e t '' O) := by
  let S := rotation D M ho hn hℓ hT e⁻¹
  let T₁ := S.trans (axisBoost D M S.openTarget S.target hℓ hT 0 t)
  let T₂ := T₁.trans (rotation D M T₁.openTarget T₁.target hℓ hT e)
  exact retarget D M T₂ (by rw [Set.image_image, Set.image_image]; rfl)

#check @rotation
#print axioms rotation
#check @rotation_unitary
#print axioms rotation_unitary
#check @axisBoost
#print axioms axisBoost
#check @axisBoost_unitary
#print axioms axisBoost_unitary
#check @retarget
#print axioms retarget
#check @retarget_unitary
#print axioms retarget_unitary
#check @directional
#print axioms directional

end Affine
end StressTensor.IsingIII.DoubleCone
end
