module

public import UniqueCFT.Selection.PotentialLabel
import Mathlib.Tactic.Linarith

/-! An integrable envelope for difference quotients of time-smoothed
observations. The exponential kernel need not be differentiated at its
corner, and the raw observation may have either sign. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Set Filter
open scoped Topology

variable {α h : ℝ}

theorem timeKernel_neg (α x : ℝ) : timeKernel α (-x) = timeKernel α x := by
  rw [timeKernel, timeKernel, abs_neg]

/-- Forward shifts of size at most one preserve the exponential envelope. -/
theorem timeKernel_add (hα : 0 < α) (hh : |h| ≤ 1) (x : ℝ) :
    timeKernel α (x + h) ≤ Real.exp α * timeKernel α x := by
  simpa only [sub_neg_eq_add, add_comm h, timeKernel_neg] using timeKernel_shift hα hh (-x)

/-- Relative lower bound at an arbitrary second observation point. -/
theorem timeKernel_loss (hα : 0 < α) (x y : ℝ) :
    timeKernel α x - timeKernel α y ≤ α * |x - y| * timeKernel α x := by
  have hh : |y| - |x| ≤ |x - y| :=
    (abs_sub_abs_le_abs_sub y x).trans_eq (abs_sub_comm _ _)
  have he : 1 - α * |x - y| ≤ Real.exp (-α * |y| - -α * |x|) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith only [mul_le_mul_of_nonneg_left hh hα.le]
  have hk := mul_le_mul_of_nonneg_right he (timeKernel_nonneg hα x)
  rw [show Real.exp (-α * |y| - -α * |x|) * timeKernel α x = timeKernel α y by
    unfold timeKernel
    rw [mul_left_comm, ← Real.exp_add, sub_add_cancel]] at hk
  linarith only [hk]

/-- Uniform difference-quotient bound at a positive step. -/
theorem timeKernel_rate (hα : 0 < α) (hh : 0 < h) (hh' : h ≤ 1) (x : ℝ) :
    |h⁻¹ * (timeKernel α (x + h) - timeKernel α x)| ≤
      α * Real.exp α * timeKernel α x := by
  have hx := timeKernel_add hα ((abs_of_pos hh).le.trans hh') x
  have h₁ := timeKernel_loss hα (x + h) x
  have h₂ := timeKernel_loss hα x (x + h)
  rw [add_sub_cancel_left, abs_of_pos hh] at h₁
  rw [abs_sub_comm, add_sub_cancel_left, abs_of_pos hh] at h₂
  have hk : timeKernel α x ≤ Real.exp α * timeKernel α x :=
    le_mul_of_one_le_left (timeKernel_nonneg hα _) (Real.one_le_exp hα.le)
  rw [abs_mul, abs_of_pos (inv_pos.mpr hh), inv_mul_le_iff₀ hh, abs_sub_le_iff]
  constructor
  · linarith only [h₁, mul_le_mul_of_nonneg_left hx (mul_pos hα hh).le]
  · linarith only [h₂, mul_le_mul_of_nonneg_left hk (mul_pos hα hh).le]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ H : Ω → ℝ} {s : ℝ}

/-- Integrability of one smoothed reading implies integrability at all
shifts in a unit window. -/
theorem integrable_time_shift (hα : 0 < α) (hh : |h| ≤ 1)
    (hx : Measurable ξ) (hH : Measurable H)
    (hi : Integrable (fun z => timeKernel α (s - ξ z) * H z) μ) :
    Integrable (fun z => timeKernel α (s + h - ξ z) * H z) μ := by
  apply (hi.abs.const_mul (Real.exp α)).mono'
  · apply Measurable.aestronglyMeasurable
    have hk := (continuous_timeKernel α).measurable
    fun_prop
  · filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (timeKernel_nonneg hα _),
      abs_of_nonneg (timeKernel_nonneg hα _), ← mul_assoc, add_sub_right_comm]
    exact mul_le_mul_of_nonneg_right (timeKernel_add hα hh _) (abs_nonneg _)

/-- At a fixed label, dominate all time difference quotients by the
absolute kernel average at the center. -/
theorem timeAverage_rate (hα : 0 < α) (hh : 0 < h) (hh' : h ≤ 1)
    (hx : Measurable ξ) (hH : Measurable H)
    (hi : Integrable (fun z => timeKernel α (s - ξ z) * H z) μ) :
    |h⁻¹ * (timeAverage α μ ξ H (s + h) - timeAverage α μ ξ H s)| ≤
      α * Real.exp α * ∫ z, |timeKernel α (s - ξ z) * H z| ∂μ := by
  have hj := integrable_time_shift hα ((abs_of_pos hh).le.trans hh') hx hH hi
  unfold timeAverage
  rw [← integral_sub hj hi, ← integral_const_mul, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      (hi.abs.const_mul (α * Real.exp α)) ?_)
  filter_upwards with z
  rw [← sub_mul, ← mul_assoc, abs_mul, abs_mul (timeKernel α _), abs_of_nonneg (timeKernel_nonneg hα _),
    ← mul_assoc, add_sub_right_comm]
  exact mul_le_mul_of_nonneg_right (timeKernel_rate hα hh hh' _) (abs_nonneg _)

end UniqueCFT.Selection
end
