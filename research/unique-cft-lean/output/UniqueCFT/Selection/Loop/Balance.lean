module

public import UniqueCFT.Selection.Loop.Straight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Averaged gain of the perimeter-subtracted disk

The time integral of the smoothed difference of straight and strip
rates has a constant upper bound. We integrate first on a compact
interval. The only cost of shifting its left endpoint grows linearly
in the absolute shift, which is integrable against the time kernel.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Real Set Entropy Entropy.Sweep Filter
open scoped Topology

variable {S : Finset Site → ℝ} {b K U α : ℝ}

theorem disk_balance (h : StripEntropy S b) (u v : ℝ) :
    π * (∫ z in u..v, straightLog S z - pairLog S z) = diskLog S v - diskLog S u := by
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [← h.disk_derivative]
  exact (h.disk_regular u v).integral_deriv_eq_sub

theorem pair_continuous (h : StripEntropy S b) : Continuous (pairLog S) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have hu : ContinuousAt (fun x : ℝ => 2*exp x) u := (continuous_exp.const_mul 2).continuousAt
  have hv := (h.stripGap_continuousAt (mul_pos two_pos (exp_pos u))).comp
    (f := fun x : ℝ => 2*exp x) hu
  exact (continuous_exp.continuousAt (x := u)).mul hv

/-- The intercept is independent of the length of the interval. -/
theorem shifted_balance (h : LogEstimate S b K U) (hx : ∀ z, 0 ≤ pairLog S z)
    (v T : ℝ) :
    (∫ z in v..T+v, straightLog S z - pairLog S z) ≤
      b + (U - diskLog S 0)/π + K*|v| := by
  have hp := (abs_nonneg _).trans (h.entropy.site 0 ∅)
  have hleft : diskLog S 0 - diskLog S v ≤ π*b + π*K*|v| := by
    rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv]
      have hs := h.rate.loss hv
      linarith only [hs, mul_nonneg pi_pos.le hp]
    · have hle := intervalIntegral.integral_mono_on hv
        ((h.entropy.continuous_straight.sub (pair_continuous h.entropy)).intervalIntegrable _ _)
        (h.entropy.integrable_straight _ _)
        (fun z _ => sub_le_self _ (hx z))
      rw [← disk_balance h.entropy]
      apply (mul_le_mul_of_nonneg_left (hle.trans (negative_tail h.entropy hv le_rfl))
        pi_pos.le).trans
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg pi_pos.le h.constant) (abs_nonneg _))
  apply le_of_mul_le_mul_left _ pi_pos
  rw [disk_balance h.entropy, mul_add, mul_add, mul_div_cancel₀ _ pi_pos.ne']
  linarith only [hleft, h.disk (T+v)]

private theorem pair_weighted (h : LogEstimate S b K U) (hx : ∀ z, 0 ≤ pairLog S z)
    (hα : 0 < α) : Weighted α (pairLog S) 0 := by
  apply ((kernel_integrable hα).mul_const K).mono'
    ((measurable_kernel α).mul ((pair_continuous h.entropy).measurable.comp
      (measurable_const.add measurable_id))).aestronglyMeasurable
  filter_upwards with v
  change ‖timeKernel α v * pairLog S (0+v)‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (timeKernel_nonneg hα v) (hx _))]
  exact mul_le_mul_of_nonneg_left (h.pair _) (timeKernel_nonneg hα v)

private theorem joint_balance (h : LogEstimate S b K U) (hx : ∀ z, 0 ≤ pairLog S z)
    (hα : 0 < α) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun z : ℝ × ℝ =>
      timeKernel α z.1 * (straightLog S (z.2+z.1) - pairLog S (z.2+z.1)))
      (volume.prod (volume.restrict (Ioc 0 T))) := by
  have hy := ((straight_prefix h).weighted hα 0).local_joint hα h.entropy.measurable_straight
    h.entropy.straight_nonneg (neg_nonpos.mpr hT) le_rfl
  have hp := (pair_weighted h hx hα).local_joint hα (pair_continuous h.entropy).measurable
    hx (neg_nonpos.mpr hT) le_rfl
  convert hy.sub hp using 1
  ext z
  simp only [zero_add, Pi.sub_apply, mul_sub]
  rw [add_comm z.1 z.2]

/-- Uniform cumulative bound for the actual difference. Bounding the two
nonnegative terms separately would give a bound linear in T. -/
theorem cumulative_balance (h : LogEstimate S b K U) (hx : ∀ z, 0 ≤ pairLog S z)
    (hα : 0 < α) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => smooth α (straightLog S) t - smooth α (pairLog S) t) volume 0 T ∧
    (∫ t in (0:ℝ)..T, smooth α (straightLog S) t - smooth α (pairLog S) t) ≤
      b + (U - diskLog S 0)/π + K * (∫ v, timeKernel α v * |v|) := by
  have hj := joint_balance h hx hα hT
  have he (t : ℝ) : smooth α (straightLog S) t - smooth α (pairLog S) t =
      ∫ v, timeKernel α v * (straightLog S (t+v) - pairLog S (t+v)) := by
    have hy := (straight_prefix h).weighted hα t
    have hp := (pair_weighted h hx hα).all hα (pair_continuous h.entropy).measurable t
    simp only [smooth, mul_sub]
    exact (integral_sub hy hp).symm
  simp_rw [he]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT, intervalIntegral.integral_of_le hT]
  refine ⟨hj.integral_prod_right, ?_⟩
  rw [← integral_integral_swap
    (f := fun v t => timeKernel α v * (straightLog S (t+v) - pairLog S (t+v))) hj]
  have h₁ := (kernel_integrable hα).mul_const (b+(U-diskLog S 0)/π)
  have h₂ := (moment_integrable hα).const_mul K
  apply (integral_mono hj.integral_prod_left (h₁.add h₂) ?_).trans_eq
  · simp only [Pi.add_apply]
    rw [integral_add h₁ h₂, integral_mul_const, kernel_mass hα, one_mul, integral_const_mul]
  · intro v
    simp only [Pi.add_apply, integral_const_mul]
    rw [← intervalIntegral.integral_of_le hT,
      intervalIntegral.integral_comp_add_right (fun z => straightLog S z - pairLog S z), zero_add]
    exact (mul_le_mul_of_nonneg_left (shifted_balance h hx v T) (timeKernel_nonneg hα v)).trans_eq
      (by ring)

end UniqueCFT.Selection.Loop
end
