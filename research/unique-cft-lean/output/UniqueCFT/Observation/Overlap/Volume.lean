module

public import UniqueCFT.Observation.Collision.Volume
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Volume constants for the collision estimate in a three-dimensional
cube. The ambient measure can be any submeasure of Lebesgue volume and
its diameter bound is used only almost everywhere. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory Observation.Collision

/-- Square root of the volume of the enclosing unit-scale cube. -/
def volumeConstant (L : ℝ) : ℝ := Real.sqrt ((2 * max 1 L) ^ 3)

theorem one_le_volumeConstant (L : ℝ) : 1 ≤ volumeConstant L := by
  rw [volumeConstant, Real.one_le_sqrt]
  exact one_le_pow₀ (by linarith only [le_max_left (1 : ℝ) L])

variable {μ : Measure (Fin 3 → ℝ)} {s : Regime} {L : ℝ}

private theorem volume_from_diameter (hm : μ ≤ volume) {S : Set (Fin 3 → ℝ)}
    {z : Fin 3 → ℝ} {r : ℝ} (hr : 0 < r)
    (hS : ∀ᵐ x ∂μ, x ∈ S → ‖x - z‖ ≤ max 1 L * r) :
    μ.real S ≤ (volumeConstant L * r ^ (3 / 2 : ℝ)) ^ 2 := by
  have hM : 0 ≤ max 1 L := zero_le_one.trans (le_max_left _ _)
  have hset : S ≤ᵐ[μ] Metric.closedBall z (max 1 L * r) := by
    filter_upwards [hS] with x hx h
    exact Metric.mem_closedBall.mpr ((dist_eq_norm _ _).trans_le (hx h))
  have hvol := (measure_mono_ae hset).trans (hm _)
  rw [Real.volume_pi_closedBall z (mul_nonneg hM hr.le), Fintype.card_fin] at hvol
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans_eq
  rw [ENNReal.toReal_ofReal (by positivity), volumeConstant, mul_pow (Real.sqrt _),
    Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast hr.le,
    show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring

/-- The same constant covers the total mass and every smaller ball. -/
theorem volume_bound_of_diameter (hm : μ ≤ volume)
    (hdiam : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ‖y - x‖ ≤ L * s.l) :
    VolumeBound s μ (volumeConstant L) := by
  refine ⟨one_le_volumeConstant _, ?_, ?_⟩
  · by_cases hμ : μ = 0
    · rw [hμ]
      simpa using sq_nonneg (volumeConstant L * s.l ^ (3 / 2 : ℝ))
    let := (⟨hμ⟩ : NeZero μ)
    obtain ⟨x, hx⟩ := hdiam.exists
    exact volume_from_diameter hm (z := x) s.pos
      (hx.mono fun _ hy _ => hy.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) s.pos.le))
  · intro x r hr
    apply volume_from_diameter hm (z := x) hr
    refine Filter.Eventually.of_forall fun y hy => ?_
    have h := Metric.mem_closedBall.mp hy
    rw [dist_eq_norm] at h
    exact h.trans (le_mul_of_one_le_left hr.le (le_max_left _ _))

end UniqueCFT.Overlap
end
