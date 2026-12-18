module

public import StressTensor.Contact.Projection
public import StressTensor.Unit.ShellBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Interpolate the mirror loss at a variable shell with a fraction
of the signed gain. The width comparison always uses the same width
and the same support radius as the corresponding actual cell. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter QFTModel.Ising3D StressTensor.Unit

variable {r R s t a θ δ u l ω D : ℝ}

theorem compensation_pos (h₁ : 0 < a) (h₂ : 0 < t) (θ : ℝ) :
    0 < compensation θ a t := by unfold compensation; positivity

theorem compensation_mono (ha : 0 < a) (hθ : 0 ≤ θ) (hr : 0 ≤ r) (ht : r ≤ t) :
    compensation θ a r ≤ compensation θ a t := by
  unfold compensation
  exact mul_le_mul (pow_le_pow_left₀ hr ht _)
    (Real.rpow_le_rpow (mul_nonneg ha.le hr) (mul_le_mul_of_nonneg_left ht ha.le) hθ)
    (by positivity) (pow_nonneg (hr.trans ht) _)

theorem compensation_ratio (ha : 0 < a) (hr : 0 < r) (ht : 0 < t) (θ : ℝ) :
    compensation θ a t * (r/t)^(3+θ) = compensation θ a r := by
  rw [compensation,compensation,Real.rpow_add (by positivity : 0 < r/t),
    Real.rpow_ofNat,div_pow]
  have he : (a*t)^θ * (r/t)^θ = (a*r)^θ := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show a*t*(r/t) = a*r by field_simp]
  calc
    _ = r^3 * ((a*t)^θ * (r/t)^θ) := by field_simp
    _ = _ := by rw [he]

theorem compensation_far (ha : 0 < a) (hr : 0 < r) (ht : r ≤ t/4)
    (hθ : θ ≤ δ) :
    compensation θ a t * (r / (t/4))^(3 + δ) ≤ compensation θ a (4*r) := by
  have ht' : 0 < t := by linarith
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (by positivity)
      ((div_le_one (by positivity : 0 < t/4)).mpr ht) (add_le_add_right hθ 3))
    (compensation_pos ha ht' θ).le).trans_eq ?_
  rw [show r / (t/4) = 4*r/t by ring]
  exact compensation_ratio ha (by positivity) ht' θ

theorem compensation_unit (ha : 0 < a) (ht : 0 < t) (hu : a*t ≤ 1) (hθ : 0 ≤ θ) :
    compensation θ a t * (t/4)^(-3 : ℝ) ≤ 4^3 := by
  have hh := Real.rpow_le_one (by positivity : 0 ≤ a*t) hu hθ
  rw [compensation,Real.rpow_neg (by positivity : 0 ≤ t/4),Real.rpow_ofNat]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (pow_nonneg ht.le 3)) (by positivity)).trans_eq
      (by field_simp)

def shellCost (D ω θ : ℝ) := ((8*D) / 1) ^ (3 + θ) * 2 ^ (θ - ω * (3 + θ))

/-- Apply the support estimate at unit exterior radius, then transfer
the result to every shell using the compensation ratio. -/
theorem compensation_width (hR : 1 ≤ R) (hl₀ : 0 < l) (hl : l < 1) (hD : 0 < D)
    (hr : 0 < r) (hr' : r ≤ D * width l R * (R / width l R) ^ ω)
    (hθ : 0 < θ) (hω : ω * (3 + θ) ≤ θ) :
    compensation θ R⁻¹ (8*r) * width l R ^ (-3 : ℝ) ≤ shellCost D ω θ := by
  have hR' := zero_lt_one.trans_le hR
  have ht := cutoff_power (r := 8*r) (K := 8*D) (τ := 0) hR (width_pos l R)
    (width_upper hl.le hR) (by norm_num) (by positivity) (by positivity)
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hr' (by norm_num : (0:ℝ) ≤ 8))
    (by norm_num : (0:ℝ) < 1) hθ (sub_nonneg.mpr hω)
    (mul_nonneg hl₀.le
      (sub_nonneg.mpr hω))
  rw [one_mul,sub_zero,Real.rpow_neg hR'.le,Real.rpow_ofNat] at ht
  have hs := compensation_ratio (inv_pos.mpr hR') (by positivity : 0 < 8*r) hR' θ
  rw [← hs,mul_assoc]
  have he : compensation θ R⁻¹ R = R^3 := by
    simp only [compensation,inv_mul_cancel₀ hR'.ne',Real.one_rpow,mul_one]
  rw [he]
  refine (mul_le_mul_of_nonneg_left ht (pow_nonneg hR'.le 3)).trans_eq ?_
  unfold shellCost
  field_simp

end StressTensor.Contact
end
