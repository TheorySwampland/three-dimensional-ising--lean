module

public import StressTensor.IsingIII.RealTime.Schur.Wedge
public import UniqueCFT.Conformal.Spectrum.Vertical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Separation by a translated pair of magnetic wedges, in the physical
coordinates used by the ordinary real test fields. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Separate

open Filter Set UniqueCFT UniqueCFT.Geometry UniqueCFT.GNS.Spectrum
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTModel.Ising3D

theorem open_region (e : Circle) (b : Point 2) : IsOpen (Schur.region e b) :=
  (Schur.motion e b).isOpenMap _ ((Wedge.isOpen_region 0).preimage Diamond.nullFrame.continuous)

theorem open_opposite (e : Circle) (b : Point 2) : IsOpen (Schur.opposite e b) :=
  Schur.open_opposite e b

private def turnBack (x : Point 2) : Point 2 := ![x 0,-x 1,-x 2]

private theorem turnBack_motion (e : Circle) (b x : Point 2) :
    Schur.motion (-e) b (turnBack x) = Schur.motion e b x := by
  change Matrix.mulVec (SpatialRotation.matrix (-e)) (turnBack x) + b =
    Matrix.mulVec (SpatialRotation.matrix e) x + b
  congr 1
  funext i
  fin_cases i <;>
    simp [SpatialRotation.matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, turnBack]

private theorem turnBack_region (x : Point 2) :
    Diamond.nullFrame x ∈ Wedge.opposite 0 ↔
      Diamond.nullFrame (turnBack x) ∈ Wedge.region 0 := by
  rw [Wedge.opposite, Set.mem_preimage, neg_zero]
  change Wedge.reflect (Diamond.nullFrame x) ∈ Wedge.region (Wedge.const 0) ↔
    Diamond.nullFrame (turnBack x) ∈ Wedge.region (Wedge.const 0)
  rw [Wedge.region_const]
  change (0 < -(x 1 - x 0) ∧ 0 < -(x 1 + x 0)) ↔
    (0 < -x 1 - x 0 ∧ 0 < -x 1 + x 0)
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem opposite_eq (e : Circle) (b : Point 2) :
    Schur.opposite e b = Schur.region (-e) b := by
  have hm (u : Point 2 ≃ₜ Point 2) (S : Set (Point 2)) (x : Point 2) :
      u x ∈ u '' S ↔ x ∈ S := by
    refine ⟨?_, fun hx => ⟨x,hx,rfl⟩⟩
    rintro ⟨y,hy,he⟩
    exact u.injective he ▸ hy
  ext q
  obtain ⟨x,rfl⟩ := (Schur.motion e b).surjective q
  rw [Schur.opposite, Schur.region, hm, ← turnBack_motion e b x, hm]
  exact turnBack_region x

theorem null_spacelike (x y : Point 2) :
    Wedge.spacelike (Diamond.nullFrame x) (Diamond.nullFrame y) ↔ Spacelike (x-y) := by
  rw [Diamond.nullFrame_spacelike, Spacelike, square_eq, Fin.sum_univ_two]
  simp only [Pi.sub_apply, Fin.succ_zero_eq_one, show (1 : Fin 2).succ = 2 from rfl]
  constructor <;> intro h <;> nlinarith

theorem null_motion (e : Circle) (b x : Point 2) :
    Diamond.nullFrame (Schur.motion e b x) =
      SpatialRotation.turn e (Diamond.nullFrame x) + Diamond.nullFrame b := by
  change Diamond.nullFrame (SpatialRotation.physical e x + b) =
    Diamond.nullFrame (SpatialRotation.physical e (Diamond.nullFrame.symm (Diamond.nullFrame x))) + _
  rw [map_add, ContinuousLinearEquiv.symm_apply_apply]

theorem spacelike_of_wedge {x y : Point 2} {e : Circle} {b : Point 2}
    (hx : x ∈ Schur.region e b) (hy : y ∈ Schur.opposite e b) : Spacelike (x-y) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  rw [← null_spacelike, null_motion, null_motion, ← Completion.spacelike_translate,
    ← SpatialRotation.spacelike_turn]
  exact Wedge.spacelike_opposite hu hv

theorem spacelike_iff {x y : Point 2} :
    Spacelike (x-y) ↔ ∃ (e : Circle) (b : Point 2),
      x ∈ Schur.region e b ∧ y ∈ Schur.opposite e b := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨e,c,hx,hy⟩ := Completion.vertical ((null_spacelike x y).mpr h)
    let b := Diamond.nullFrame.symm c
    let v := -(SpatialRotation.physical e⁻¹ b)
    have ht (z : Point 2) : Schur.motion e⁻¹ v (Schur.motion e b z) = z := by
      change SpatialRotation.physical e⁻¹ (SpatialRotation.physical e z + b) + v = z
      have hi : SpatialRotation.physical e⁻¹ (SpatialRotation.physical e z) = z :=
        (SpatialRotation.physical e).symm_apply_apply z
      rw [map_add,hi,add_assoc,show SpatialRotation.physical e⁻¹ b + v = 0 from
        add_neg_cancel _,add_zero]
    refine ⟨e⁻¹,v,⟨Schur.motion e b x,?_,ht x⟩,⟨Schur.motion e b y,?_,ht y⟩⟩
    · rwa [Set.mem_preimage, null_motion, show Diamond.nullFrame b = c from
        Diamond.nullFrame.apply_symm_apply _]
    · rwa [Set.mem_preimage, null_motion, show Diamond.nullFrame b = c from
        Diamond.nullFrame.apply_symm_apply _]
  · rintro ⟨e,b,hx,hy⟩
    exact spacelike_of_wedge hx hy

theorem separated_of_wedge {f g : RealTest} {e : Circle} {b : Point 2}
    (hf : Edge.Supported (Schur.region e b) f)
    (hg : Edge.Supported (Schur.opposite e b) g) : Edge.Separated f g :=
  fun _ hx _ hy => spacelike_of_wedge (hf.2 hx) (hg.2 hy)

end StressTensor.IsingIII.RealTime.Separate
end
