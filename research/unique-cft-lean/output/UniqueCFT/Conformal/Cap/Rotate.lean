module

public import UniqueCFT.Geometry.Sector.Wedge
public import UniqueCFT.Conformal.Spectrum.Rotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The spatial rotation of a cap. The complex position has coordinates
(x,z), whereas the null angle is measured from the positive z-axis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open UniqueCFT.Geometry Geometry.Wedge Geometry.Pulse Geometry.Sector GNS.Spectrum
open scoped Real

def rotate (θ : ℝ) := SpatialRotation.turn (Circle.exp (-θ))

theorem projection_rotate (θ : ℝ) (p : Point) : projection θ (rotate θ p) = -p.1 := by
  rw [rotate,SpatialRotation.coordinates,projection_ofSpaceTime,rotation_apply,
    Circle.coe_exp,Complex.mul_im,Complex.mul_re,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,Real.cos_neg,Real.sin_neg]
  simp only [time,position]
  linear_combination -((p.1+p.2.2)/2) * Real.sin_sq_add_cos_sq θ

theorem opposite_rotate (θ : ℝ) (p : Point) :
    projection (θ + π) (rotate θ p) = p.2.2 := by
  have he : time (rotate θ p) = time p := SpatialRotation.time_turn _ _
  rw [projection_add_pi,projection_rotate]
  unfold time at he
  linarith only [he]

theorem rotate_mem_image_iff (θ : ℝ) (p : Point) (S : Set Point) :
    rotate θ p ∈ rotate θ '' S ↔ p ∈ S := by
  constructor
  · rintro ⟨q,hq,he⟩
    exact (rotate θ).injective he ▸ hq
  · exact fun h => ⟨p,h,rfl⟩

theorem wedge_rotate (s b θ : ℝ) : rotate θ '' wedge s b 0 = wedge s b θ := by
  rw [wedge_zero]
  ext p
  obtain ⟨q,rfl⟩ := (rotate θ).surjective p
  rw [rotate_mem_image_iff]
  simp only [wedge,Set.mem_ofPred_eq,projection_rotate,
    opposite_rotate,neg_lt]

end UniqueCFT.Cap
end
