module

public import UniqueCFT.Geometry.Repair.Angle
public import UniqueCFT.Geometry.Repair.Map
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact action of the fractional linear map on the lower circle
tangent at the origin. Both coordinates have a common positive
denominator, equal to the squared modulus of the complex denominator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RepairArc

open Set Real

def denom (r t : ℝ) := 1 + (angleScale r^2-1)/2 * (1-cos t)

variable {t r : ℝ}

private theorem half_sin (t : ℝ) : sin t = 2 * sin (t/2) * cos (t/2) := by
  rw [← sin_two_mul,mul_div_cancel₀ _ two_ne_zero]

private theorem half_cosine (t : ℝ) : cos t = 1 - 2 * sin (t/2)^2 := by
  have h := cos_two_mul (t/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  linarith only [h,sin_sq_add_cos_sq (t/2)]

theorem denom_half (r t : ℝ) :
    denom r t = cos (t/2)^2 + angleScale r^2 * sin (t/2)^2 := by
  rw [denom,half_cosine]
  linear_combination -(sin_sq_add_cos_sq (t/2))

theorem denom_pos (r : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < denom r t := by
  rw [denom_half]
  have := half_cos ht
  positivity

private theorem sin_double (u : ℝ) : sin (2*arctan u) = 2*u / (1+u^2) := by
  rw [sin_two_mul,sin_arctan,cos_arctan,mul_assoc,div_mul_div_comm,← sq,sq_sqrt (by positivity)]
  ring

private theorem cos_double (u : ℝ) : cos (2*arctan u) = (1-u^2) / (1+u^2) := by
  rw [cos_two_mul,cos_arctan,div_pow,sq_sqrt (by positivity)]
  field_simp
  ring

theorem sin_theta (r : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    sin (theta r t) = angleScale r * sin t / denom r t := by
  have hc := half_cos ht
  rw [theta,sin_double,tan_eq_sin_div_cos,denom_half,half_sin t]
  field_simp

theorem cos_theta (r : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    cos (theta r t) = 1 + angleScale r^2 * (cos t-1) / denom r t := by
  have hc := half_cos ht
  rw [theta,cos_double,tan_eq_sin_div_cos,denom_half,half_cosine t]
  field_simp
  ring

theorem bend_tip (hr : r ∈ Icc (2:ℝ) 4) (ht : t ∈ Icc (0:ℝ) 1) :
    bend ⟨r*sin t,r*(cos t-1)⟩ =
      ⟨RepairRadius.small r * sin (theta r t),RepairRadius.small r * (cos (theta r t)-1)⟩ := by
  have hp : 0 < angleScale r := (by norm_num : (0:ℝ)<7/3).trans_le (angleScale_bounds hr).1
  have hd := denom_pos r ht
  have he : RepairRadius.small r * sin (theta r t) = r*sin t / denom r t := by
    rw [sin_theta r ht]
    change r / angleScale r * _ = _
    field_simp
  have hf : RepairRadius.small r * (cos (theta r t)-1) =
      r*angleScale r*(cos t-1)/denom r t := by
    rw [cos_theta r ht,add_sub_cancel_left]
    change r / angleScale r * _ = _
    field_simp
  have hz : (1 + Complex.I * (⟨r*sin t,r*(cos t-1)⟩ : ℂ)/3) ≠ 0 := by
    intro h
    have h₀ := congrArg Complex.re h
    simp at h₀
    have hn := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ r by linarith only [hr.1]) (sub_nonpos.mpr (cos_le_one t))
    linarith
  rw [he,hf,bend,div_eq_iff hz]
  apply Complex.ext
  · simp
    field_simp
    unfold denom angleScale
    ring
  simp
  field_simp
  unfold denom angleScale
  linear_combination -r^2 * sin_sq_add_cos_sq t

end UniqueCFT.Geometry.RepairArc
end
