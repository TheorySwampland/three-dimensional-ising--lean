module

public import StressTensor.IsingIII.WardCharge.Surface.Ball.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! The open physical ball and its null frontier. A volume-preserving
homeomorphism transports the Euclidean statements to the coordinates
used by the correlation kernels. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Surface.Ball

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Set
open scoped Topology ENNReal

variable {r : ℝ}

private def physical : Point 2 ≃ₜ EuclideanSpace ℝ (Fin 3) :=
  (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm

private theorem physical_dist (u o : Point 2) : dist (physical u) (physical o) = radius (u - o) := by
  rw [dist_eq_norm, radius_eq_norm, WithLp.toLp_sub]
  rfl

private theorem interior_preimage (o : Point 2) (r : ℝ) :
    interiorSet o r = physical ⁻¹' Metric.ball (physical o) r := by
  ext u
  rw [mem_preimage, Metric.mem_ball, physical_dist]
  rfl

private theorem sphere_preimage (o : Point 2) (r : ℝ) :
    {u | radius (u - o) = r} = physical ⁻¹' Metric.sphere (physical o) r := by
  ext u
  rw [mem_preimage, Metric.mem_sphere, physical_dist]
  rfl

theorem interior_open (o : Point 2) (r : ℝ) : IsOpen (interiorSet o r) := by
  rw [interior_preimage]
  exact Metric.isOpen_ball.preimage physical.continuous

theorem closure_compact (o : Point 2) (hr : 0 < r) : IsCompact (closure (interiorSet o r)) := by
  rw [interior_preimage, ← physical.preimage_closure, closure_ball _ hr.ne',
    physical.isCompact_preimage]
  exact isCompact_closedBall _ _

theorem closure_eq (o : Point 2) (hr : 0 < r) :
    closure (interiorSet o r) = {u | radius (u - o) ≤ r} := by
  rw [interior_preimage, ← physical.preimage_closure, closure_ball _ hr.ne']
  ext u
  rw [mem_preimage, Metric.mem_closedBall, physical_dist]
  rfl

theorem frontier_eq (o : Point 2) (hr : 0 < r) :
    frontier (interiorSet o r) = {u | radius (u - o) = r} := by
  rw [interior_preimage, ← physical.preimage_frontier, frontier_ball _ hr.ne', sphere_preimage]

/-- The physical sphere is null for three-dimensional volume. -/
theorem sphere_null (o : Point 2) (hr : 0 < r) :
    volume {u | radius (u - o) = r} = 0 := by
  have hp : MeasurePreserving physical volume volume := PiLp.volume_preserving_toLp (Fin 3)
  rw [sphere_preimage, hp.measure_preimage Metric.isClosed_sphere.measurableSet.nullMeasurableSet,
    volume.addHaar_sphere_of_ne_zero _ hr.ne']

theorem outward_continuous (o : Point 2) (r : ℝ) : Continuous (outward o r) := by
  unfold outward
  fun_prop

theorem outward_point (o : Point 2) (hr : 0 < r) (w : Direction) :
    outward o r (point o r w) = normal w := by
  rw [outward, point, add_sub_cancel_left, inv_smul_smul₀ hr.ne']

/-- The angular parametrization exhausts the frontier. -/
theorem point_range (o : Point 2) (hr : 0 < r) :
    range (point o r) = frontier (interiorSet o r) := by
  rw [frontier_eq o hr]
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr (point_radius o hr)) ?_
  intro u hu
  change radius (u - o) = r at hu
  have hw : WithLp.toLp 2 (outward o r u) ∈ Direction := by
    rw [Direction, Metric.mem_sphere, dist_zero_right, outward, WithLp.toLp_smul,
      norm_smul, ← radius_eq_norm, hu, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      inv_mul_cancel₀ hr.ne']
  refine ⟨⟨_, hw⟩, ?_⟩
  change o + r • outward o r u = u
  rw [outward, smul_inv_smul₀ hr.ne', add_sub_cancel]

end StressTensor.IsingIII.WardCharge.Surface.Ball
end
