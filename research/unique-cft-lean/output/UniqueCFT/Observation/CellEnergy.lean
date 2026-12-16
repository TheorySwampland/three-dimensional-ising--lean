module

public import UniqueCFT.Observation.TilingGeometry
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Group.Integral

/-! The homogeneous two-point integral on a translated three-dimensional
cube. A single affine change of variables on the pair supplies the volume
factor, independently of any convergence of sampled correlations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory Tiling

/-- Majorant on a ball in the sup norm, with the same restriction on
both insertion points. -/
def ballEnergy (Δ : ℝ) (c : Space) (u : ℝ) (z : Space × Space) : ℝ :=
  (Metric.closedBall (c, c) u).indicator
    (fun p : Space × Space => ‖p.2 - p.1‖ ^ (-2 * Δ)) z

theorem ballEnergy_nonneg (Δ : ℝ) (c : Space) (u : ℝ) (z : Space × Space) :
    0 ≤ ballEnergy Δ c u z := by
  unfold ballEnergy
  exact Set.indicator_nonneg (fun p _ => Real.rpow_nonneg (norm_nonneg _) _) _

variable {u : ℝ}

theorem ballEnergy_rescale (Δ : ℝ) (c : Space) (hu : 0 < u) (z : Space × Space) :
    ballEnergy Δ c u z =
      u ^ (-2 * Δ) * ballEnergy Δ 0 1 (u⁻¹ • (z - (c, c))) := by
  have h : u⁻¹ • (z - (c, c)) ∈ Metric.closedBall ((0, 0) : Space × Space) 1 ↔
      z ∈ Metric.closedBall (c, c) u := by
    change _ ∈ Metric.closedBall 0 1 ↔ _
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hu), inv_mul_le_iff₀ hu, mul_one, Metric.mem_closedBall,
      dist_eq_norm]
  unfold ballEnergy
  by_cases hz : z ∈ Metric.closedBall (c, c) u
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (h.mpr hz)]
    change ‖z.2 - z.1‖ ^ (-2 * Δ) =
      u ^ (-2 * Δ) * ‖u⁻¹ • (z.2 - c) - u⁻¹ • (z.1 - c)‖ ^ (-2 * Δ)
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hu), Real.mul_rpow (inv_pos.mpr hu).le (norm_nonneg _),
      Real.inv_rpow hu.le, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hu _).ne',
      one_mul]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt h.mp hz), mul_zero]

/-- Exact exponent of the double integral. -/
theorem integral_ballEnergy (Δ : ℝ) (c : Space) (hu : 0 < u) :
    (∫ z, ballEnergy Δ c u z ∂(volume : Measure Space).prod volume) =
      (u ^ (3 - Δ)) ^ 2 * ∫ z, ballEnergy Δ 0 1 z ∂(volume : Measure Space).prod volume := by
  let : Measure.IsAddHaarMeasure ((volume : Measure Space).prod (volume : Measure Space)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hd : Module.finrank ℝ (Space × Space) = 6 := by
    rw [Module.finrank_prod]
    simp [Space]
  have he : u ^ (-2 * Δ) * u ^ 6 = (u ^ (3 - Δ)) ^ 2 := by
    rw [← Real.rpow_natCast u 6, ← Real.rpow_add hu, ← Real.rpow_mul_natCast hu.le]
    push_cast
    congr 1
    ring
  simp_rw [ballEnergy_rescale Δ c hu]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => ballEnergy Δ 0 1 (u⁻¹ • x)),
    Measure.integral_comp_inv_smul_of_nonneg _ (ballEnergy Δ 0 1) hu.le, hd,
    smul_eq_mul, ← mul_assoc, he]

end UniqueCFT.Observation
end
