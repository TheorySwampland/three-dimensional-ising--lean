module

public import StressTensor.IsingIII.DoubleCone.Affine.Axis
public import StressTensor.IsingIII.RealTime.Schur.Wedge

/-! Physical motions of the right wedge. The full graph equivalences
use the specified boost and translation times rotation on the magnetic GNS. -/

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

open RealTime.Schur (region)

theorem wedge_null : wedge = Diamond.nullFrame ⁻¹' Geometry.Wedge.region 0 :=
  Set.ext fun x => (Modular.Bisognano.wedge_mem (x := x)).symm

theorem boost_wedge (t : ℝ) : Diamond.boostEquiv 0 t '' wedge = wedge := by
  have he : Geometry.Wedge.boost (Real.exp t) '' Geometry.Wedge.region 0 =
      Geometry.Wedge.region 0 := by
    rw [Geometry.Wedge.boost_region (Real.exp_pos t), smul_zero]
  rw [wedge_null]
  refine Eq.trans (b := Diamond.nullFrame ⁻¹'
    (Geometry.Wedge.boost (Real.exp t) '' Geometry.Wedge.region 0)) ?_ (by rw [he])
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨Diamond.nullFrame y,hy,(Edge.boost_nullFrame t y).symm⟩
  · rintro ⟨y,hy,hyx⟩
    refine ⟨Diamond.nullFrame.symm y, by simpa only [Set.mem_preimage,
      ContinuousLinearEquiv.apply_symm_apply] using hy, Diamond.nullFrame.injective ?_⟩
    rwa [Edge.boost_nullFrame, ContinuousLinearEquiv.apply_symm_apply]

def boostRight (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (t : ℝ) : Transfer D M wedge wedge :=
  retarget D M (axisBoost D M isOpen_wedge wedge_nonempty hℓ hT 0 t) (boost_wedge t)

theorem boostRight_unitary (t : ℝ) :
    (boostRight D M hℓ hT t).U = boostUnitary R 0 t := by
  rw [boostRight, retarget_unitary, axisBoost_unitary]

theorem moved_region (e : Circle) (b : Point 2) :
    (fun x => x + b) '' (SpatialRotation.physical e '' wedge) = region e b := by
  rw [wedge_null, Set.image_image]
  rfl

def spatial (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (e : Circle) (b : Point 2) : Transfer D M wedge (region e b) :=
  let S := rotation D M isOpen_wedge wedge_nonempty hℓ hT e
  retarget D M (S.trans (translation D M S.openTarget S.target b)) (moved_region e b)

theorem spatial_unitary (e : Circle) (b : Point 2) :
    (spatial D M hℓ hT e b).U = GNS.translationUnitary R b * SpatialRotation.unitary R e := by
  unfold spatial
  rw [retarget_unitary]
  change (rotation D M isOpen_wedge wedge_nonempty hℓ hT e).U.trans
    (GNS.translationUnitary R b) = _
  rw [rotation_unitary]
  rfl

def movedWedge (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (L : Tensor) (hL : IsProperOrthochronous L) (b : Point 2) :
    Transfer D M wedge ((fun x => L.mulVec x + b) '' wedge) :=
  let S := lorentz D M isOpen_wedge wedge_nonempty hℓ hT L hL
  retarget D M (S.trans (translation D M S.openTarget S.target b)) (Set.image_image _ _ _)

theorem movedWedge_unitary (L : Tensor) (hL : IsProperOrthochronous L) (b : Point 2) :
    (movedWedge D M hℓ hT L hL b).U =
      GNS.translationUnitary R b * (RealTime.Motion.lorentz R hL).U := by
  unfold movedWedge
  rw [retarget_unitary]
  rfl

#check @wedge_null
#print axioms wedge_null
#check @boost_wedge
#print axioms boost_wedge
#check @boostRight
#print axioms boostRight
#check @boostRight_unitary
#print axioms boostRight_unitary
#check @moved_region
#print axioms moved_region
#check @spatial
#print axioms spatial
#check @spatial_unitary
#print axioms spatial_unitary
#check @movedWedge
#print axioms movedWedge
#check @movedWedge_unitary
#print axioms movedWedge_unitary

end Affine
end StressTensor.IsingIII.DoubleCone
end
