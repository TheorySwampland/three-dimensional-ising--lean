module

public import UniqueCFT.Selection.PotentialAngle
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith

/-! A concrete, smooth upper cutoff for the power-law angular table.
The lower endpoint is left untruncated. The normalization is explicit
and bounded uniformly for small positive exponents. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set Real
open scoped ContDiff Interval

/-- Smooth nonincreasing cutoff, equal to one through the lower half
and zero on the upper quarter. -/
def angleCut (x : ℝ) := smoothTransition (3 - 4 * x)

theorem angleCut.smooth : ContDiff ℝ ∞ angleCut := by
  exact smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => 3 - 4 * x))

theorem angleCut.nonneg (x : ℝ) : 0 ≤ angleCut x := smoothTransition.nonneg _
theorem angleCut.le_one (x : ℝ) : angleCut x ≤ 1 := smoothTransition.le_one _

theorem angleCut.lower {x : ℝ} (hx : x ≤ 1 / 2) : angleCut x = 1 :=
  smoothTransition.one_of_one_le (by linarith only [hx] : 1 ≤ 3 - 4 * x)

theorem angleCut.upper {x : ℝ} (hx : 3 / 4 ≤ x) : angleCut x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith only [hx] : 3 - 4 * x ≤ 0)

theorem angleCut.antitone : Antitone angleCut := by
  intro x y hxy
  exact smoothTransition.monotone (show 3 - 4 * y ≤ 3 - 4 * x by linarith only [hxy])

/-- Normalizing mass of the unscaled density. -/
def angleMass (p : ℝ) := ∫ u in (0 : ℝ)..1, u ^ (p - 1) * angleCut u

/-- Normalized truncated power density. -/
def powerDensity (p u : ℝ) := (angleMass p)⁻¹ * (u ^ (p - 1) * angleCut u)

variable {p : ℝ}

theorem angleMass.integrable (hp : 0 < p) :
    IntervalIntegrable (fun u => u ^ (p - 1) * angleCut u) volume 0 1 :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith only [hp] : -1 < p - 1)).mul_continuousOn
    angleCut.smooth.continuous.continuousOn

/-- Explicit two-sided normalization for any positive exponent. -/
theorem angleMass.bounds (hp : 0 < p) :
    (1 / 2 : ℝ) ^ p / p ≤ angleMass p ∧ angleMass p ≤ 1 / p := by
  have he : -1 < p - 1 := by linarith only [hp]
  have hi := angleMass.integrable hp
  constructor
  · have hcmp := intervalIntegral.integral_mono_interval le_rfl
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact mul_nonneg (rpow_nonneg hu.1.le _) (angleCut.nonneg _)) hi
    have hl : (∫ u in (0 : ℝ)..(1 / 2), u ^ (p - 1) * angleCut u) =
        ∫ u in (0 : ℝ)..(1 / 2), u ^ (p - 1) := by
      apply intervalIntegral.integral_congr_uIoo
      rw [uIoo_of_lt (by norm_num : (0 : ℝ) < 1 / 2)]
      intro u hu
      simp only [angleCut.lower hu.2.le, mul_one]
    rw [hl, integral_rpow (.inl he), sub_add_cancel, zero_rpow hp.ne', sub_zero] at hcmp
    exact hcmp
  · have hcmp := intervalIntegral.integral_mono_on zero_le_one hi
      (intervalIntegral.intervalIntegrable_rpow' he) (fun u hu =>
        mul_le_of_le_one_right (rpow_nonneg hu.1 _) (angleCut.le_one _))
    rw [integral_rpow (.inl he), sub_add_cancel, zero_rpow hp.ne', sub_zero, one_rpow] at hcmp
    exact hcmp

theorem angleMass.positive (hp : 0 < p) : 0 < angleMass p :=
  (div_pos (rpow_pos_of_pos (by norm_num) _) hp).trans_le (angleMass.bounds hp).1

theorem powerDensity.measurable (p : ℝ) : Measurable (powerDensity p) := by
  have hm := angleCut.smooth.continuous.measurable
  unfold powerDensity
  fun_prop

theorem powerDensity.nonneg (hp : 0 < p) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ powerDensity p u :=
  mul_nonneg (inv_pos.mpr (angleMass.positive hp)).le
    (mul_nonneg (rpow_nonneg hu _) (angleCut.nonneg u))

/-- The density used for the angular table meets the pure-power comparison
assumptions and needs no further normalization. -/
theorem powerDensity.angleDensity (hp : 0 < p) : AngleDensity (powerDensity p) p := by
  refine ⟨hp, fun _ hu => powerDensity.nonneg hp hu.1.le,
    (angleMass.integrable hp).const_mul _, ?_, (angleMass p)⁻¹, ?_⟩
  · unfold powerDensity
    rw [intervalIntegral.integral_const_mul]
    exact inv_mul_cancel₀ (angleMass.positive hp).ne'
  · intro u hu
    rw [powerDensity, angleCut.lower hu.2.le, mul_one]

end UniqueCFT.Selection
end
