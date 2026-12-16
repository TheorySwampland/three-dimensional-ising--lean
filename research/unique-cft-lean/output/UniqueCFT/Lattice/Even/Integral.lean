module

public import UniqueCFT.Lattice.Even.Grid
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! Integrability of the singular majorant on a bounded observation region.
The change of variables keeps the first point and subtracts it from the
second. The translated difference then lies in a ball of twice the radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sampling

open MeasureTheory QFTInfra.Foundation

/-- Lebesgue volume in an observation ball in the sup norm. -/
def localVolume (R : ℝ) : Measure (Point 2) :=
  volume.restrict (Metric.closedBall 0 R)

instance (R : ℝ) : IsFiniteMeasure (localVolume R) :=
  ⟨by simp only [localVolume, Measure.restrict_apply_univ]
      exact (isCompact_closedBall (0 : Point 2) R).measure_lt_top⟩

theorem ae_mem_ball (R : ℝ) : ∀ᵐ x ∂localVolume R, ‖x‖ ≤ R := by
  simpa only [localVolume, Metric.mem_closedBall, dist_zero_right] using
    (ae_restrict_mem (μ := volume) (s := Metric.closedBall (0 : Point 2) R)
      measurableSet_closedBall)

theorem ae_pair (R : ℝ) :
    ∀ᵐ z ∂(localVolume R).prod (localVolume R),
      z.1 ≠ z.2 ∧ ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R := by
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · filter_upwards [ae_mem_ball R] with x hx
    have : ∀ᵐ y ∂localVolume R, y ≠ x :=
      ae_restrict_of_ae (volume.ae_ne x)
    filter_upwards [this, ae_mem_ball R] with y hxy hy
    exact ⟨hxy.symm, hx, hy⟩
  · exact (isOpen_ne_fun continuous_fst continuous_snd).measurableSet.inter
      ((isClosed_le continuous_fst.norm continuous_const).measurableSet.inter
        (isClosed_le continuous_snd.norm continuous_const).measurableSet)

theorem integrable_norm_rpow {α : ℝ} (hα : α < 3) (R : ℝ) :
    Integrable (fun x => ‖x‖ ^ (-α)) (localVolume R) := by
  have hd : Module.finrank ℝ (Point 2) = 3 := by
    change Module.finrank ℝ (Fin 3 → ℝ) = 3
    simp
  have hl : LocallyIntegrable (fun x : Point 2 => ‖x‖ ^ (-α)) volume := by
    apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := α) (by omega) (by simpa [hd])
    · exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
    · apply Measurable.aestronglyMeasurable
      fun_prop
  exact hl.integrableOn_isCompact (isCompact_closedBall _ _)

theorem integrable_difference_rpow {α : ℝ} (hα : α < 3) (R : ℝ) :
    Integrable (fun z => ‖z.2 - z.1‖ ^ (-α)) ((localVolume R).prod (localVolume R)) := by
  have hi := (integrable_const (μ := localVolume R) (1 : ℝ)).mul_prod
    (integrable_norm_rpow hα (2 * R))
  simp only [one_mul, localVolume, Measure.prod_restrict] at hi
  have hp := ((measurePreserving_prod_sub (volume : Measure (Point 2)) volume).restrict_preimage
    (measurableSet_closedBall.prod measurableSet_closedBall)).integrable_comp_of_integrable hi
  rw [localVolume, Measure.prod_restrict]
  refine hp.mono_measure (Measure.restrict_mono ?_ le_rfl)
  intro z hz
  refine ⟨hz.1, Metric.mem_closedBall.mpr ?_⟩
  rw [dist_zero_right]
  have hx := Metric.mem_closedBall.mp hz.1
  have hy := Metric.mem_closedBall.mp hz.2
  rw [dist_zero_right] at hx hy
  exact (norm_sub_le z.2 z.1).trans (by linarith)

end UniqueCFT.Sampling
end
