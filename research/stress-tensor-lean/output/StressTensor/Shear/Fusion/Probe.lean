module

public import StressTensor.Shear.Fusion.Basic
public import StressTensor.Joint.Probe.Basic
public import StressTensor.Lower.Scale
import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Positivity

/-! Normalized pinching probes transform as densities. This avoids assuming
a preferred profile for a point of the magnetic field. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Fusion

open MeasureTheory Filter UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (IsUnitBumpAt isUnitBumpAt_unitBumpTest unitBumpTest)
open StressTensor.Joint
open scoped Topology

variable {r : ℝ} {x : Point 2} {f : ℕ → RealTest}

theorem exists_pinches (x : Point 2) : ∃ f, Pinches x f := by
  obtain ⟨a, _, ha, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  refine ⟨fun n => unitBumpTest x (a n) (ha n),fun δ hδ => ?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn
  exact (isUnitBumpAt_unitBumpTest x (a n) (ha n)).mono hn.le

def transport (c : Point 2) (hr : 0 < r) (f : RealTest) : RealTest :=
  (r ^ 3)⁻¹ • (Lower.rescale hr f).compSubConstCLM ℝ c

theorem transport_apply (c : Point 2) (hr : 0 < r) (f : RealTest) (y : Point 2) :
    transport c hr f y = (r ^ 3)⁻¹ * f (r⁻¹ • (y-c)) := rfl

theorem pinch_transport (hf : Pinches x f) (c : Point 2) (hr : 0 < r) :
    Pinches (c+r • x) (fun n => transport c hr (f n)) := by
  intro δ hδ
  filter_upwards [hf (δ / r) (div_pos hδ hr)] with n hn
  refine ⟨fun y => mul_nonneg (by positivity) (hn.nonneg _), ?_, ?_⟩
  · let : Measure.IsAddHaarMeasure (volume : Measure (Point 2)) :=
      Measure.pi.isAddHaarMeasure (fun _ : Fin 3 => (volume : Measure ℝ))
    have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
    simp only [transport_apply]
    rw [integral_const_mul, integral_sub_right_eq_self (fun y => f n (r⁻¹ • y)),
      Measure.integral_comp_inv_smul volume (fun y => f n y) r, hd,
      abs_of_pos (pow_pos hr 3), smul_eq_mul, hn.mass, mul_one, inv_mul_cancel₀ (by positivity)]
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm, ← sub_sub]
  have hz := hn.support (show r⁻¹ • (y-c) ∈ Function.support ⇑(f n) from
    right_ne_zero_of_mul (by simpa only [Function.mem_support,transport_apply] using hy :
      (r^3)⁻¹ * f n (r⁻¹ • (y-c)) ≠ 0))
  rw [Metric.mem_closedBall,dist_eq_norm,le_div_iff₀ hr,mul_comm,
    ← Real.norm_of_nonneg hr.le, ← norm_smul,Real.norm_of_nonneg hr.le,smul_sub,smul_inv_smul₀ hr.ne'] at hz
  exact hz

/-- The ambient sup norm need not be invariant, but Lebesgue measure is. -/
theorem rigid_volume (U : Rigid) :
    MeasurePreserving U.motion.toMeasurableEquiv volume volume := by
  have hdet : |U.Q.det| = 1 := by
    rw [← abs_one (α := ℝ)]
    apply abs_eq_iff_mul_self_eq.mpr
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, mul_one]
      using congrArg Matrix.det U.orthogonal
  have hn : U.Q.det ≠ 0 := abs_ne_zero.mp (by rw [hdet]; exact one_ne_zero)
  have hm : MeasurePreserving U.Q.mulVec volume volume := by
    refine ⟨U.Q.mulVecLin.continuous_of_finiteDimensional.measurable, ?_⟩
    rw [← Matrix.coe_mulVecLin, ← Matrix.toLin'_apply',
      Real.map_matrix_volume_pi_eq_smul_volume_pi hn, abs_inv, hdet, inv_one,
      ENNReal.ofReal_one, one_smul]
  exact (measurePreserving_add_right volume U.shift).comp hm

theorem pinch_reflect (hf : Pinches x f) (y : Point 2) :
    Pinches ((mirror y).motion x) (fun n => (mirror y).pull (f n)) := by
  intro δ hδ
  filter_upwards [hf (δ/2) (half_pos hδ)] with n hn
  refine ⟨fun z => by rw [Rigid.pull_apply]; exact hn.nonneg _, ?_, ?_⟩
  · simp only [Rigid.pull_apply]
    exact ((rigid_volume (mirror y)).integral_comp (mirror y).motion.toMeasurableEquiv.measurableEmbedding (f n)).trans hn.mass
  intro z hz
  rw [Function.mem_support, Rigid.pull_apply] at hz
  have he := hn.support hz
  rw [Metric.mem_closedBall, dist_eq_norm] at he ⊢
  refine (UniqueCFT.norm_le_euclidean_radius _).trans ?_
  rw [← mirror_radius y (z - _), mirror_sub, mirror_twice]
  exact (radius_bound _).trans (by linarith)

end StressTensor.Shear.Fusion
end
