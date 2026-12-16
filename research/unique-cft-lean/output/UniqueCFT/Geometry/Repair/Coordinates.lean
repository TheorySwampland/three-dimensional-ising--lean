module

public import UniqueCFT.Geometry.Repair.Tip
public import UniqueCFT.Geometry.ArcMotion
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Coordinates of the transformed contact

The tangent frame at the moving contact has a fractional expression
with real positive constant term. The reciprocal of a signed radius
acquires one common additive correction on the two sides.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RepairArc

open Set Real CapGraph

def unit (t : ℝ) : ℂ := ⟨cos t,sin t⟩

def ray (r t : ℝ) : ℂ := ⟨r*sin t,r*(cos t-1)⟩

def chart (r t : ℝ) (z : ℂ) := unit t * (z - ray r t)

def divisor (z : ℂ) := 1 + Complex.I*z/3

def horizontal (r t : ℝ) := (1+r/3)*sin t/3

def vertical (r t : ℝ) := ((1+r/3)*cos t-r/3)/3

def coefficient (r t : ℝ) : ℂ := ⟨horizontal r t,vertical r t⟩

variable {r t : ℝ} {z : ℂ}

theorem unit_turn (t : ℝ) (z : ℂ) : unit t * z = turn (-t) z := by
  apply Complex.ext <;> simp only [unit,Complex.mul_re,Complex.mul_im,
    turn_re,turn_im,cos_neg,sin_neg] <;> ring

theorem chart_eq (r t : ℝ) (z : ℂ) :
    chart r t z = turn (-t) z + (⟨-(r*sin t),-(r*(1-cos t))⟩ : ℂ) := by
  rw [chart,mul_sub,unit_turn]
  apply Complex.ext <;> simp only [unit,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,ray]
  · ring
  linear_combination -r * sin_sq_add_cos_sq t

theorem divisor_ne (hz : z.im < 3) : divisor z ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp [divisor] at he
  linarith

theorem divisor_ray (r : ℝ) (t : ℝ) :
    divisor (ray r t) = ⟨1+r/3-r*cos t/3,r*sin t/3⟩ := by
  apply Complex.ext <;> simp [divisor,ray]
  ring

theorem divisor_sq (r t : ℝ) :
    (divisor (ray r t)).re^2 + (divisor (ray r t)).im^2 = denom r t := by
  rw [divisor_ray]
  dsimp only [denom,angleScale]
  linear_combination (r^2/9) * sin_sq_add_cos_sq t

theorem unit_divisor (r : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (denom r t : ℂ) * unit (theta r t) = unit t * divisor (ray r t)^2 := by
  have hd := denom_pos r ht
  rw [divisor_ray]
  apply Complex.ext <;> simp only [unit,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,pow_two,sin_theta r ht,cos_theta r ht,zero_mul,add_zero,sub_zero]
  · field_simp
    unfold denom angleScale
    linear_combination (-r^2*cos t+6*r+2*r^2) * sin_sq_add_cos_sq t
  field_simp
  unfold angleScale
  linear_combination (r^2*sin t) * sin_sq_add_cos_sq t

theorem factor_divisor (r t : ℝ) (z : ℂ) :
    ((denom r t : ℂ) + coefficient r t * chart r t z) * divisor (ray r t) =
      (denom r t : ℂ) * divisor z := by
  have hc : coefficient r t * unit t * divisor (ray r t) = (denom r t : ℂ)*Complex.I/3 := by
    rw [show (denom r t:ℂ)*Complex.I/3 = ⟨0,denom r t/3⟩ by
      apply Complex.ext <;> simp,divisor_ray,←divisor_sq,divisor_ray]
    apply Complex.ext <;> simp only [unit,coefficient,horizontal,vertical,
      Complex.mul_re,Complex.mul_im]
    · linear_combination -(r^2*sin t/27+r*sin t/9) * sin_sq_add_cos_sq t
    linear_combination (1/3 + 2*r/9 + r^2/27 - (r/9+r^2/27)*cos t) * sin_sq_add_cos_sq t
  rw [chart,add_mul,←mul_assoc (coefficient r t),mul_right_comm _ (z - ray r t),hc]
  unfold divisor
  ring

theorem chart_bend (hr : r ∈ Icc (2:ℝ) 4) (ht : t ∈ Icc (0:ℝ) 1)
    (hz : z.im < 3) :
    chart (RepairRadius.small r) (theta r t) (bend z) *
      ((denom r t : ℂ) + coefficient r t * chart r t z) = chart r t z := by
  have hp : divisor (ray r t) ≠ 0 := divisor_ne (by
    change r*(cos t-1) < 3
    exact (mul_nonpos_of_nonneg_of_nonpos (by linarith [hr.1])
      (sub_nonpos.mpr (cos_le_one t))).trans_lt (by norm_num))
  have hu := divisor_ne hz
  have he : ray (RepairRadius.small r) (theta r t) = bend (ray r t) := (bend_tip hr ht).symm
  have hd : bend z - bend (ray r t) =
      (z-ray r t)/(divisor z * divisor (ray r t)) := by
    change z / divisor z - ray r t / divisor (ray r t) = _
    rw [div_sub_div _ _ hu hp]
    congr 1
    unfold divisor
    ring
  apply mul_right_cancel₀ hp
  rw [mul_assoc,factor_divisor,chart,he,hd]
  calc
    _ = ((denom r t:ℂ)*unit (theta r t)) * (z - ray r t) / divisor (ray r t) := by
      field_simp
    _ = _ := by
      rw [unit_divisor r ht,chart]
      field_simp

end UniqueCFT.Geometry.RepairArc
end
