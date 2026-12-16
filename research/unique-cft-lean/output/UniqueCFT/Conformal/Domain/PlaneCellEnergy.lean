module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrability and the uniform scaling bound for a pair of insertions
in a square on the magnetic time-zero plane. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Metric

private abbrev Surface := Fin 2 → ℝ

private theorem cell_integrable {Δ : ℝ} (hhi : Δ < 1) (c : Surface) (r : ℝ) :
    Integrable (fun z : Surface × Surface => ‖z.2 - z.1‖ ^ (-2 * Δ))
      (volume.restrict (closedBall (c,c) r)) := by
  have hd : Module.finrank ℝ Surface = 2 := by simp [Surface]
  have hl : LocallyIntegrable (fun x : Surface => ‖x‖ ^ (-2 * Δ)) volume := by
    apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := 2 * Δ) (by omega)
      (by rw [hd]; norm_num; linarith)
    · exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul, neg_mul]
    · apply Measurable.aestronglyMeasurable
      fun_prop
  have h₁ : Integrable (fun _ => (1 : ℝ)) (volume.restrict (closedBall c r)) :=
    (locallyIntegrable_const _).integrableOn_isCompact (isCompact_closedBall _ _)
  have hi := h₁.mul_prod (hl.integrableOn_isCompact (isCompact_closedBall 0 (2*r)))
  simp only [one_mul, Measure.prod_restrict] at hi
  have hp := ((measurePreserving_prod_sub (volume : Measure Surface) volume).restrict_preimage
    (measurableSet_closedBall.prod measurableSet_closedBall)).integrable_comp_of_integrable hi
  rw [← closedBall_prod_same]
  refine hp.mono_measure (Measure.restrict_mono ?_ le_rfl)
  intro z hz
  refine ⟨hz.1, mem_closedBall.mpr ?_⟩
  rw [dist_zero_right, ← dist_eq_norm]
  exact (dist_triangle_right z.2 z.1 c).trans (by
    have h₁ := mem_closedBall.mp hz.1
    have h₂ := mem_closedBall.mp hz.2
    linarith)

/-- Majorant on a ball in the sup norm, with the same restriction on
both insertion points. -/
private def ballEnergy (Δ : ℝ) (c : Surface) (u : ℝ) (z : Surface × Surface) : ℝ :=
  (Metric.closedBall (c, c) u).indicator
    (fun p : Surface × Surface => ‖p.2 - p.1‖ ^ (-2 * Δ)) z

variable {u : ℝ}

private theorem ballEnergy_rescale (Δ : ℝ) (c : Surface) (hu : 0 < u) (z : Surface × Surface) :
    ballEnergy Δ c u z =
      u ^ (-2 * Δ) * ballEnergy Δ 0 1 (u⁻¹ • (z - (c, c))) := by
  have h : u⁻¹ • (z - (c, c)) ∈ Metric.closedBall ((0, 0) : Surface × Surface) 1 ↔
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
private theorem integral_ballEnergy (Δ : ℝ) (c : Surface) (hu : 0 < u) :
    (∫ z, ballEnergy Δ c u z ∂(volume : Measure Surface).prod volume) =
      (u ^ (2 - Δ)) ^ 2 * ∫ z, ballEnergy Δ 0 1 z ∂(volume : Measure Surface).prod volume := by
  let : Measure.IsAddHaarMeasure ((volume : Measure Surface).prod (volume : Measure Surface)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hd : Module.finrank ℝ (Surface × Surface) = 4 := by
    rw [Module.finrank_prod]
    simp [Surface]
  have he : u ^ (-2 * Δ) * u ^ 4 = (u ^ (2 - Δ)) ^ 2 := by
    rw [← Real.rpow_natCast u 4, ← Real.rpow_add hu, ← Real.rpow_mul_natCast hu.le]
    push_cast
    congr 1
    ring
  simp_rw [ballEnergy_rescale Δ c hu]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => ballEnergy Δ 0 1 (u⁻¹ • x)),
    Measure.integral_comp_inv_smul_of_nonneg _ (ballEnergy Δ 0 1) hu.le, hd,
    smul_eq_mul, ← mul_assoc, he]

/-- The two-point exponent is strictly below the codimension-two
diagonal threshold. -/
theorem cell_energy {Δ : ℝ} (_hlo : 0 ≤ Δ) (hhi : Δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Fin 2 → ℝ) (r : ℝ), 0 < r →
      Integrable (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) => ‖z.2 - z.1‖ ^ (-2 * Δ))
        (volume.restrict (Metric.closedBall (c,c) r)) ∧
      (∫ z : (Fin 2 → ℝ) × (Fin 2 → ℝ) in Metric.closedBall (c,c) r,
        ‖z.2 - z.1‖ ^ (-2 * Δ)) ≤ C * (r ^ (2 - Δ)) ^ 2 := by
  let I := ∫ z, ballEnergy Δ 0 1 z ∂(volume : Measure Surface).prod volume
  refine ⟨max 1 I, zero_lt_one.trans_le (le_max_left _ _),
    fun c r hr => ⟨cell_integrable hhi c r, ?_⟩⟩
  change (∫ z in closedBall (c,c) r, ‖z.2 - z.1‖ ^ (-2 * Δ)
    ∂(volume : Measure Surface).prod volume) ≤ _
  rw [← integral_indicator measurableSet_closedBall]
  exact (integral_ballEnergy Δ c hr).trans_le
    ((mul_comm _ I).trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
