module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointwise comparison of a likelihood ratio with its logarithm. These
scalar bounds supply the finite difference estimate of Ising II, (8b). -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

variable {u v : ℝ}

/-- The residual after replacing the density increment by the logarithmic
increment weighted by the reference density. -/
def logResidual (u v : ℝ) : ℝ := v - u - u * (Real.log v - Real.log u)

/-- For positive densities, division by the reference density recovers
the elementary nonnegative residual of the log likelihood ratio. -/
theorem logResidual_eq_ratio (hu : 0 < u) (hv : 0 < v) :
    logResidual u v = u * (v / u - 1 - Real.log (v / u)) := by
  simp only [logResidual, Real.log_div hv.ne' hu.ne', mul_sub, mul_div_cancel₀ _ hu.ne', mul_one]

theorem logResidual_nonneg (hu : 0 < u) (hv : 0 < v) : 0 ≤ logResidual u v := by
  rw [logResidual_eq_ratio hu hv]
  exact mul_nonneg hu.le (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos hv hu)))

/-- Symmetrization gives the integrand of the Jeffreys divergence. -/
theorem logResidual_add_reverse (u v : ℝ) :
    logResidual u v + logResidual v u = (v - u) * (Real.log v - Real.log u) := by
  unfold logResidual
  ring

theorem abs_sub_le_log (hu : 0 < u) (hv : 0 < v) :
    |v - u| ≤ (u + v) * |Real.log v - Real.log u| := by
  have hl := logResidual_nonneg hu hv
  have hr := logResidual_nonneg hv hu
  unfold logResidual at hl hr
  rw [abs_sub_le_iff]
  constructor
  · calc
      v - u ≤ v * (Real.log v - Real.log u) := by linarith
      _ ≤ v * |Real.log v - Real.log u| := mul_le_mul_of_nonneg_left (le_abs_self _) hv.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hu.le) (abs_nonneg _)
  · calc
      u - v ≤ u * (Real.log u - Real.log v) := by linarith
      _ ≤ u * |Real.log v - Real.log u| := by
        rw [abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) hu.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hv.le) (abs_nonneg _)

/-- The symmetrized divergence is bounded by the squared log increment
under the two density weights. -/
theorem jeffreys_le_log_square (hu : 0 < u) (hv : 0 < v) :
    (v - u) * (Real.log v - Real.log u) ≤ (u + v) * (Real.log v - Real.log u) ^ 2 := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right (abs_sub_le_log hu hv) (abs_nonneg _)).trans_eq ?_
  rw [mul_assoc, ← sq, sq_abs]

/-- Nonnegativity of the reverse residual controls the one-sided error. -/
theorem logResidual_le_log_square (hu : 0 < u) (hv : 0 < v) :
    logResidual u v ≤ (u + v) * (Real.log v - Real.log u) ^ 2 := by
  refine (le_add_of_nonneg_right (logResidual_nonneg hv hu)).trans ?_
  rw [logResidual_add_reverse]
  exact jeffreys_le_log_square hu hv

end UniqueCFT.Observation
end
