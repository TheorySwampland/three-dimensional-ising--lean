module

public import UniqueCFT.Conformal.Pressure.Average.Rectangle
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Right limits for the horizontal and vertical averages. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Diamond.Domain Geometry.Wedge Filter Set MeasureTheory Complex
open scoped InnerProductSpace ENNReal Topology Interval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : TubeAxis H} {U : Flow (Motion H)} {r : ℝ}
    (h : ∀ t : ℝ, ∀ x, A.act t x = U t x)
include h

omit h in
theorem average_norm (hr : 0 < r) (x : H) : ‖average U r x‖ ≤ ‖x‖ := by
  have hb : ‖∫ t in (0 : ℝ)..r, U t x‖ ≤ ‖x‖ * |r - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => (U t).norm_map x |>.le
  rw [← mul_average hr, norm_smul, Real.norm_eq_abs, sub_zero, abs_of_pos hr, mul_comm ‖x‖] at hb
  exact le_of_mul_le_mul_left hb hr

theorem average_sub (r : ℝ) (x y : H) :
    average U r (x - y) = average U r x - average U r y := by
  simp_rw [average, map_sub]
  rw [intervalIntegral.integral_sub ((continuous_orbit h x).intervalIntegrable _ _)
    ((continuous_orbit h y).intervalIntegrable _ _), smul_sub]

variable [CompleteSpace H]

omit h in
theorem interval_average_tendsto {f : ℝ → H} (hf : Continuous f) :
    Tendsto (fun r : ℝ => r⁻¹ • ∫ t in (0 : ℝ)..r, f t) (𝓝[>] 0) (𝓝 (f 0)) := by
  have hd := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 0)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  simpa only [zero_add, intervalIntegral.integral_same, sub_zero] using hd.tendsto_slope_zero_right

theorem average_tendsto (v : H) :
    Tendsto (fun r => average U r v) (𝓝[>] 0) (𝓝 v) := by
  have hh := interval_average_tendsto (continuous_orbit h v)
  rw [U.zero] at hh
  exact hh

theorem heat_average_tendsto (x : H) :
    Tendsto (fun u : ℝ => u⁻¹ • ∫ t in (0 : ℝ)..u, heat A t x) (𝓝[>] 0) (𝓝 x) := by
  have hc : Continuous (fun t => heat A (max 0 t) x) :=
    (heat_continuous A x).comp_continuous (continuous_const.max continuous_id)
      (fun _ => le_max_left _ _)
  have hh := interval_average_tendsto hc
  rw [max_self, heat_zero h] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (show 0 < u from hu).le] at ht
  simp only [max_eq_right ht.1]

end UniqueCFT.Entropy.Pressure
end
