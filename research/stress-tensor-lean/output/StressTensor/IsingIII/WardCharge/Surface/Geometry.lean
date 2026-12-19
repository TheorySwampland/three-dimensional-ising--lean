module

public import StressTensor.IsingIII.WardCharge.Surface.Basic

/-! The physical radius is the Euclidean norm after the change of
coordinates to the space carrying angular area. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Surface

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology ContDiff

instance areaFinite : IsFiniteMeasure area := by
  unfold area
  infer_instance

theorem radius_eq_norm (u : Point 2) :
    radius u = ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 3))‖ := by
  simp [radius, EuclideanSpace.norm_eq]

theorem radius_continuous : Continuous radius := by
  simp_rw [show radius = fun u : Point 2 => ‖WithLp.toLp 2 u‖ from funext radius_eq_norm]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).norm

theorem normal_radius (w : Direction) : radius (normal w) = 1 := by
  rw [normal, radius_eq_norm, WithLp.toLp_ofLp]
  simpa only [Metric.mem_sphere, dist_zero_right] using w.property

theorem normal_continuous : Continuous normal :=
  (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtypeVal

theorem point_radius (o : Point 2) {t : ℝ} (ht : 0 < t) (w : Direction) :
    radius (point o t w - o) = t := by
  rw [point, add_sub_cancel_left, radius_eq_norm, WithLp.toLp_smul, norm_smul,
    ← radius_eq_norm, normal_radius, mul_one, Real.norm_eq_abs, abs_of_pos ht]

theorem point_continuous (o : Point 2) :
    Continuous (fun z : ℝ × Direction => point o z.1 z.2) :=
  continuous_const.add (continuous_fst.smul (normal_continuous.comp continuous_snd))

end StressTensor.IsingIII.WardCharge.Surface
end
