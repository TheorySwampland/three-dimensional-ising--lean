module

public import UniqueCFT.Conformal.Cap.WedgeRay
public import UniqueCFT.Conformal.Cap.Rotate
public import UniqueCFT.Conformal.Spectrum.CompletedGround
public import UniqueCFT.Conformal.Spectrum.RotationAction
public import UniqueCFT.Geometry.Wedge.Covariance
import Mathlib.Tactic.Linarith

/-! Rotation and translation of the ordinary magnetic wedge. Its
commutant reverses the two null thresholds as well as the direction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Geometry Geometry.Sector GNS.Spectrum UniqueCFT.Modular.Bisognano
open scoped Real

theorem twice_opposite (θ : ℝ) (p : Wedge.Point) :
    projection (θ+π+π) p = projection θ p := by
  rw [projection_add_pi,projection_add_pi]
  ring

theorem wedge_base : wedge 0 0 0 = Wedge.region 0 := by
  rw [wedge_zero,neg_zero]
  exact (Wedge.region_const 0).symm

theorem wedge_rotate_opposite (θ : ℝ) :
    rotate θ '' Wedge.opposite 0 = wedge 0 0 (θ+π) := by
  rw [Wedge.opposite,neg_zero,← wedge_base,wedge_zero]
  ext p
  obtain ⟨q,rfl⟩ := (rotate θ).surjective p
  rw [rotate_mem_image_iff]
  simp only [Set.mem_preimage,Set.mem_ofPred_eq,Wedge.reflect,wedge,twice_opposite,
    opposite_rotate,projection_rotate]
  simp [and_comm]

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

abbrev face (s b θ : ℝ) := (completedGround hμ hR).net.alg (wedge s b θ)

theorem face_ray (s b θ t : ℝ) :
    Wedge.conjugate (GNS.translationUnitary R (t • ray θ)) (face hμ hR s b θ) =
      face hμ hR s (b+t) θ := by
  unfold face
  rw [Diamond.conjugate_net R (completed_covariant hμ hR),wedge_shift_ray]

theorem face_opposite_ray (s b θ t : ℝ) :
    Wedge.conjugate (GNS.translationUnitary R (t • ray θ)) (face hμ hR s b (θ+π)) =
      face hμ hR (s+t) b (θ+π) := by
  unfold face
  rw [Diamond.conjugate_net R (completed_covariant hμ hR),wedge_shift,
    twice_opposite,projection_ray_pi,projection_ray,add_zero]

theorem face_time (s b θ t : ℝ) :
    Wedge.conjugate (GNS.translationUnitary R (t • Diamond.time)) (face hμ hR s b θ) =
      face hμ hR (s+t) (b+t) θ := by
  unfold face
  rw [Diamond.conjugate_net R (completed_covariant hμ hR),wedge_shift_time]

theorem wedge_origin_duality (θ : ℝ) :
    (face hμ hR 0 0 θ).commutant = face hμ hR 0 0 (θ+π) := by
  let U := SpatialRotation.unitary R (Circle.exp (-θ))
  have h (S : Set Wedge.Point) : Wedge.conjugate U ((completedGround hμ hR).net.alg S) =
      (completedGround hμ hR).net.alg (rotate θ '' S) :=
    Completion.conjugate_net (N := (ground hμ hR).net) (e := rotate θ)
      (SpatialRotation.spacelike_turn _) (fun T _ => SpatialRotation.image R _ T) S
  have hb : Wedge.conjugate U ((completedGround hμ hR).net.cut 0) = face hμ hR 0 0 θ := by
    rw [Wedge.Net.cut,h,← wedge_base,wedge_rotate]
  rw [← hb,Wedge.conjugate_commutant,completed_duality hμ hR,h,wedge_rotate_opposite]

theorem wedge_duality (s b θ : ℝ) :
    (face hμ hR s b θ).commutant = face hμ hR b s (θ+π) := by
  have he : (face hμ hR s s θ).commutant = face hμ hR s s (θ+π) := by
    have hx := congrArg (Wedge.conjugate (GNS.translationUnitary R (s • Diamond.time)))
      (wedge_origin_duality hμ hR θ)
    rwa [← Wedge.conjugate_commutant,face_time,face_time,zero_add] at hx
  have hx := congrArg (Wedge.conjugate (GNS.translationUnitary R ((b-s) • ray θ))) he
  rwa [← Wedge.conjugate_commutant,face_ray,face_opposite_ray,add_sub_cancel] at hx

end UniqueCFT.Cap
end
