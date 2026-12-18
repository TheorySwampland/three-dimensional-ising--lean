module

public import StressTensor.Orbit.Basic
import Mathlib.MeasureTheory.Group.Integral

/-! A truncated power kernel has a uniform square bound on every row,
including arbitrary shifted or reflected rows. Truncation is only at
large distances, and is harmless on the physical support. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open MeasureTheory Filter UniqueCFT.Sampling QFTInfra.Foundation StressTensor.Separation

def power (β R : ℝ) (x : Point 2) : ℝ :=
  (Metric.closedBall (0 : Point 2) R).indicator (fun t => ‖t‖ ^ (-β)) x

theorem power_nonneg (β R : ℝ) (x : Point 2) : 0 ≤ power β R x :=
  Set.indicator_nonneg (fun _ _ => by positivity) x

theorem power_measurable (β R : ℝ) : Measurable (power β R) :=
  (show Measurable (fun t : Point 2 => ‖t‖ ^ (-β)) by fun_prop).indicator
    measurableSet_closedBall

theorem power_apply {R : ℝ} (β : ℝ) (x : Point 2) (hx : ‖x‖ ≤ R) :
    power β R x = ‖x‖ ^ (-β) :=
  Set.indicator_of_mem (Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hx)) _

theorem power_eq {β R : ℝ} {x y : Point 2} (h : ‖x‖ = ‖y‖) :
    power β R x = power β R y := by
  simp only [power, Set.indicator, Metric.mem_closedBall, dist_zero_right, h]

theorem power_isometry (β R : ℝ) (g : Fin 4) (x y t : Point 2) :
    power β R (act g x + t - y) = power β R (x - act g (y - t)) := by
  apply power_eq
  rw [show act g x + t - y = act g x - (y - t) by abel]
  simpa only [act_twice] using act_distance g x (act g (y - t))

theorem power_reverse (β R : ℝ) (x y : Point 2) :
    power β R (y-x) = power β R (x-y) := power_eq (norm_sub_rev _ _)

variable {β : ℝ}

theorem power_integrable_sq (hβ : β < 3 / 2) (R : ℝ) :
    Integrable (fun x => power β R x ^ 2) volume := by
  have he (x : Point 2) : power β R x ^ 2 = power (2 * β) R x := by
    unfold power
    by_cases hx : x ∈ Metric.closedBall (0 : Point 2) R
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, ← Real.rpow_mul_natCast (norm_nonneg _)]
      congr 1
      norm_num
      ring
    simp [Set.indicator_of_notMem hx]
  simp_rw [he]
  exact (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrable_norm_rpow (by linarith : 2*β < 3) R)

theorem row_bound (hβ : β < 3 / 2) (R L : ℝ) (u : Point 2) :
    Integrable (fun x => power β R (x-u) ^ 2) (localVolume L) ∧
    (∫ x, power β R (x-u) ^ 2 ∂localVolume L) ≤ ∫ x, power β R x ^ 2 := by
  have hi : Integrable (fun x => power β R (x-u) ^ 2) volume :=
    (power_integrable_sq hβ R).comp_sub_right u
  have hm : localVolume L ≤ volume := Measure.restrict_le_self
  refine ⟨hi.mono_measure hm, (integral_mono_measure hm
    (Eventually.of_forall fun _ => sq_nonneg _) hi).trans_eq ?_⟩
  exact integral_sub_right_eq_self (fun x => power β R x ^ 2) u

end StressTensor.Orbit
end
