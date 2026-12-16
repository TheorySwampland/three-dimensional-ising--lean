module

public import UniqueCFT.Conformal.Kelvin.Test
public import UniqueCFT.Conformal.Radial.Space
public import UniqueCFT.Field.Spectrum.Mirror
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The unit sphere is a translated inversion of the time-zero
plane. The pole on the sphere has zero time coordinate, so tests
off that plane avoid both the pole and its inverted image. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Chart

open Coupling GNS.Spectrum.Wick QFTInfra.Foundation Set
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

def first : Rigid where
  Q := !![0,1,0;1,0,0;0,0,1]
  orthogonal := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_succ]
  shift := ![0,1/2,0]

def last : Rigid where
  Q := 1
  orthogonal := by simp
  shift := ![0,-1,0]

theorem first_apply (x : Point 2) : first.motion x = ![x 1,x 0+1/2,x 2] := by
  rw [Rigid.motion_apply]
  funext i
  fin_cases i <;> simp [first,dotProduct,Fin.sum_univ_succ]

theorem last_apply (x : Point 2) : last.motion x = ![x 0,x 1-1,x 2] := by
  rw [Rigid.motion_apply]
  funext i
  fin_cases i <;> simp [last,sub_eq_add_neg]

theorem mirror_apply (x : Point 2) : timeMirror.motion x = ![-x 0,x 1,x 2] := by
  rw [timeMirror_apply]
  funext i
  fin_cases i <;> simp [QFTInfra.OsterwalderSchraderAxiom.timeReflection]

def point (x : Point 2) := last.motion (Kelvin.inv (first.motion x))
def scale (x : Point 2) := radius (first.motion x)^2

theorem sq_radius (x : Point 2) : radius x^2 = x 0^2 + x 1^2 + x 2^2 := by
  rw [radius_sq_eq_dotProduct]
  simp only [dotProduct,Fin.sum_univ_succ]
  simp
  ring

theorem scale_eq (x : Point 2) : scale x = x 1^2 + (x 0+1/2)^2 + x 2^2 := by
  rw [scale,sq_radius,first_apply]
  rfl

theorem scale_mirror (x : Point 2) : scale (timeMirror.motion x) = scale x - 2*x 0 := by
  rw [scale_eq,scale_eq,mirror_apply]
  simp
  ring

theorem point_apply (x : Point 2) :
    point x = ![(scale x)⁻¹*x 1,(scale x)⁻¹*(x 0+1/2)-1,(scale x)⁻¹*x 2] := by
  rw [point,last_apply,Kelvin.inv,← scale,first_apply]
  rfl

variable {x : Point 2}

theorem scale_pos (hx : first.motion x ≠ 0) : 0 < scale x :=
  sq_pos_of_pos (radius_pos_of_ne _ hx)

theorem radius_point (hx : first.motion x ≠ 0) :
    radius (point x)^2 = (scale x - 2*x 0) / scale x := by
  have hp := scale_pos hx
  rw [sq_radius,point_apply]
  simp
  field_simp
  linarith only [scale_eq x]

theorem inside_iff (hx : first.motion x ≠ 0) :
    point x ∈ inside 1 ↔ x ∈ positiveTime := by
  change radius (point x) < 1 ↔ 0 < x 0
  rw [← sq_lt_sq₀ (show 0 ≤ radius _ from Real.sqrt_nonneg _) zero_le_one,
    radius_point hx,one_pow,div_lt_one (scale_pos hx)]
  constructor <;> intro h <;> linarith

theorem outside_iff (hx : first.motion x ≠ 0) :
    point x ∈ outside 1 ↔ x ∈ negativeTime := by
  change 1 < radius (point x) ↔ x 0 < 0
  rw [← sq_lt_sq₀ zero_le_one (show 0 ≤ radius _ from Real.sqrt_nonneg _),
    radius_point hx,one_pow,one_lt_div (scale_pos hx)]
  constructor <;> intro h <;> linarith

theorem first_ne (hx : x 1 ≠ 0) : first.motion x ≠ 0 := by
  rw [first_apply]
  exact fun h => hx (congrFun h 0)

theorem mirror_ne (hx : x 1 ≠ 0) : first.motion (timeMirror.motion x) ≠ 0 :=
  first_ne (by rw [mirror_apply]; exact hx)

theorem radius_product (hx : x 1 ≠ 0) :
    radius (first.motion (timeMirror.motion x)) = radius (first.motion x)*radius (point x) := by
  apply (sq_eq_sq₀ (show 0 ≤ radius _ from Real.sqrt_nonneg _)
    (mul_nonneg (show 0 ≤ radius _ from Real.sqrt_nonneg _)
      (show 0 ≤ radius _ from Real.sqrt_nonneg _))).mp
  rw [mul_pow,← scale,← scale,scale_mirror,radius_point (first_ne hx),
    mul_div_cancel₀ _ (scale_pos (first_ne hx)).ne']

theorem reflect_point (hx : x 1 ≠ 0) :
    Kelvin.inv (point x) = point (timeMirror.motion x) := by
  have hp := scale_pos (first_ne hx)
  have hq := scale_pos (mirror_ne hx)
  have he := scale_mirror x
  rw [Kelvin.inv,radius_point (first_ne hx),← he,point_apply,point_apply]
  funext i
  fin_cases i <;> simp [show timeMirror.motion x 0 = -x 0 by
      rw [mirror_apply]; rfl,show timeMirror.motion x 1 = x 1 by rw [mirror_apply]; rfl,
    show timeMirror.motion x 2 = x 2 by rw [mirror_apply]; rfl] <;> field_simp
  linarith only [he]

end UniqueCFT.Radial.Chart
end
