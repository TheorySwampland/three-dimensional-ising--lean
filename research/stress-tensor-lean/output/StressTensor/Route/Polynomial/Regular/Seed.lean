module

public import StressTensor.Orbit.Seed
public import StressTensor.Orbit.Place
import Mathlib.MeasureTheory.Integral.Pi

/-! The two independent displacements use a common, normalized density
on the unit observation ball. The density does not depend on the mesh. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open MeasureTheory QFTInfra.Foundation UniqueCFT.Sampling

variable (r : Seed)

def seedWeight (e : Shift) : ℝ := ∏ i, r.test (e i)

theorem seedWeight_nonneg (e : Shift) : 0 ≤ seedWeight r e :=
  Finset.prod_nonneg fun i _ => r.nonneg (e i)

theorem seedWeight_measurable : Measurable (seedWeight r) :=
  Finset.measurable_prod _ fun i _ => r.test.continuous.measurable.comp (measurable_pi_apply i)

theorem seedWeight_bound (e : Shift) :
    |seedWeight r e| ≤ ‖r.test.toBoundedContinuousFunction‖ ^ 2 := by
  rw [seedWeight, Finset.abs_prod, ← Fin.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun i _ => r.test.toBoundedContinuousFunction.norm_coe_le_norm (e i))

theorem seedWeight_integrable : Integrable (seedWeight r) (configurationVolume 1 2) :=
  Integrable.of_bound (seedWeight_measurable r).aestronglyMeasurable
    (‖r.test.toBoundedContinuousFunction‖ ^ 2) (Filter.Eventually.of_forall (seedWeight_bound r))

theorem seed_mass : (∫ y, r.test y ∂localVolume 1) = 1 := by
  refine Eq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero ?_) r.mass
  intro y hy
  by_contra h
  exact hy (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact r.support y h))

theorem seedWeight_mass : (∫ e, seedWeight r e ∂configurationVolume 1 2) = 1 := by
  unfold seedWeight configurationVolume
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin 2 => localVolume 1)
    (fun _ y => r.test y)]
  simp [seed_mass r]

end StressTensor.Orbit
end
