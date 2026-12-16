module

public import UniqueCFT.Selection.PotentialWorkDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The first moment of the work density on every initial subinterval
is uniformly small with the power exponent. A boundary flux calculation
avoids any bound on the derivative of the chosen upper cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Set Real
open scoped Interval

variable {p r : ℝ}

theorem workDensity.measurable (p : ℝ) : Measurable (workDensity p) := by
  have hm := powerDensity.measurable p
  have hd := (angleCut.smooth.continuous_deriv (by simp)).measurable
  unfold workDensity
  fun_prop

theorem angleMass.inverse_le (hp : 0 < p) (hp' : p ≤ 1) : (angleMass p)⁻¹ ≤ 2 * p := by
  have he := rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) hp'
  rw [rpow_one] at he
  have hc := (div_le_iff₀ hp).mp (angleMass.bounds hp).1
  apply (inv_le_iff_one_le_mul₀ (angleMass.positive hp)).mpr
  linarith only [he, hc]

theorem angleFlux.continuous (hp : 0 < p) : Continuous (angleFlux p) :=
  continuous_const.mul ((Real.continuous_rpow_const hp.le).mul angleCut.smooth.continuous)

theorem angleFlux.nonneg (hp : 0 < p) (hr : 0 ≤ r) : 0 ≤ angleFlux p r :=
  mul_nonneg (inv_pos.mpr (angleMass.positive hp)).le
    (mul_nonneg (rpow_nonneg hr _) (angleCut.nonneg _))

theorem angleFlux.upper (hp : 0 < p) (hp' : p ≤ 1) (hr : 0 ≤ r) :
    angleFlux p r ≤ 2 * p * r ^ p :=
  mul_le_mul (angleMass.inverse_le hp hp')
    (mul_le_of_le_one_right (rpow_nonneg hr _) (angleCut.le_one _))
    (mul_nonneg (rpow_nonneg hr _) (angleCut.nonneg _)) (by positivity)

theorem angleFlux.mul_density (p : ℝ) (hr : 0 < r) :
    r * powerDensity p r = angleFlux p r := by
  rw [powerDensity, angleFlux, rpow_sub_one hr.ne']
  field_simp

theorem workDensity.first_integrable (hp : 0 < p) (hr : r ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun u => u * workDensity p u) volume 0 r := by
  have h := (workDensity.integrable hp).continuousOn_mul continuousOn_id
  apply h.mono_set
  rw [uIcc_of_le hr.1, uIcc_of_le zero_le_one]
  exact Icc_subset_Icc le_rfl hr.2

/-- Exact truncated first moment, including the boundary correction. -/
theorem workDensity.first_identity (hp : 0 < p) (hr : r ∈ Icc (0 : ℝ) 1) :
    (∫ u in (0 : ℝ)..r, u * workDensity p u) =
      2 * (∫ u in (0 : ℝ)..r, angleFlux p u) - r * angleFlux p r := by
  have hi := ((angleFlux.continuous hp).intervalIntegrable 0 r (μ := volume)).const_mul 2
  have hj := workDensity.first_integrable hp hr
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) r) :
      HasDerivAt (fun u => u * angleFlux p u)
        (2 * angleFlux p x - x * workDensity p x) x := by
    have he := (hasDerivAt_id' x).mul (angleFlux.hasDerivAt p hx.1)
    rw [one_mul, mul_sub, angleFlux.mul_density p hx.1] at he
    exact he.congr_deriv (by ring)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
    (continuous_id.mul (angleFlux.continuous hp)).continuousOn hd (hi.sub hj)
  rw [intervalIntegral.integral_sub hi hj, intervalIntegral.integral_const_mul,
    Pi.mul_apply, Pi.mul_apply, id_eq, id_eq, zero_mul, sub_zero] at he
  linarith only [he]

/-- Uniform bound for the first moment in the lower part of the density. -/
theorem workDensity.first_bound (hp : 0 < p) (hp' : p ≤ 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    (∫ u in (0 : ℝ)..r, u * workDensity p u) ≤ 4 * p * r * r ^ p := by
  have he := intervalIntegral.integral_mono_on hr.1
    ((angleFlux.continuous hp).intervalIntegrable _ _ (μ := volume))
    (intervalIntegrable_const (c := 2 * p * r ^ p)) (fun u hu =>
      (angleFlux.upper hp hp' hu.1).trans
        (mul_le_mul_of_nonneg_left (rpow_le_rpow hu.1 hu.2 hp.le) (by positivity)))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at he
  rw [workDensity.first_identity hp hr]
  linarith only [he, mul_nonneg hr.1 (angleFlux.nonneg hp hr.1)]

end UniqueCFT.Selection
end
