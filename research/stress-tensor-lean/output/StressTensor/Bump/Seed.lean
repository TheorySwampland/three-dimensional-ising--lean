module

public import StressTensor.Orbit.Seed
public import StressTensor.TwoPoint.Geometry
public import UniqueCFT.Conformal.Radial.Mirror
public import NonzeroQFT.HankelBump
import UniqueCFT.Analysis.HarmonicProfile
import UniqueCFT.Conformal.Radial.Strong
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

/-! Radial orbit profiles have Euclidean support within their scale,
even though their defining support bound uses the coordinate norm. -/

@[expose] public section
noncomputable section
namespace StressTensor.Bump

open MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open UniqueCFT.Radial (radius_scale)
open Orbit (Seed bump bump_apply)

variable (p : Seed) {r : ℝ}

/-- Evaluate a radial seed at a point of equal length on the first axis. -/
theorem seed_radius (x : Point 2) (hx : p.test x ≠ 0) : radius x ≤ 1 := by
  let z := radius x • TwoPoint.axis
  have hz : radius z = radius x := by
    apply (sq_eq_sq₀ (show 0 ≤ radius z from Real.sqrt_nonneg _)
      (show 0 ≤ radius x from Real.sqrt_nonneg _)).mp
    unfold z
    rw [UniqueCFT.radius_sq, UniqueCFT.sqLength_smul,
      ← UniqueCFT.radius_sq, TwoPoint.axis_radius, one_pow, mul_one]
  have h := (norm_le_pi_norm z 0).trans (p.support z ((p.radial hz).trans_ne hx))
  simpa only [z, Pi.smul_apply, smul_eq_mul, TwoPoint.axis, Matrix.cons_val_zero, mul_one,
    Real.norm_of_nonneg (show 0 ≤ radius x from Real.sqrt_nonneg _)] using h

theorem support_radius (hr : 0 < r) (x : Point 2) :
    Function.support ⇑(bump p r hr x) ⊆ {y | radius (y - x) ≤ r} := by
  intro y hy
  have h := seed_radius p (r⁻¹ • (y - x)) (fun he => hy (by rw [bump_apply, he, mul_zero]))
  rw [radius_scale (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one] at h
  exact h

theorem tsupport_radius (hr : 0 < r) (x : Point 2) :
    tsupport ⇑(bump p r hr x) ⊆ {y | radius (y - x) ≤ r} := by
  have hc : Continuous radius := by unfold radius; fun_prop
  exact closure_minimal (support_radius p hr x)
    (isClosed_le (hc.comp (continuous_id.sub continuous_const)) continuous_const)

theorem unit_of_seed (hr : 0 < r) (x : Point 2) : IsUnitBumpAt (bump p r hr x) x r := by
  refine ⟨fun y => mul_nonneg (pow_nonneg (inv_pos.mpr hr).le 3) (p.nonneg _), ?_, ?_⟩
  · have hn : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
    simp only [bump_apply]
    rw [integral_const_mul, integral_sub_right_eq_self (fun y => p.test (r⁻¹ • y)) x,
      Measure.integral_comp_inv_smul_of_nonneg volume _ hr.le, hn, p.mass, smul_eq_mul,
      mul_one, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hr.ne')]
  · intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (UniqueCFT.norm_le_euclidean_radius _).trans (support_radius p hr x hy)

theorem radial_of_seed (hr : 0 < r) {x u v : Point 2}
    (h : radius (u - x) = radius (v - x)) : bump p r hr x u = bump p r hr x v := by
  rw [bump_apply, bump_apply]
  refine congrArg (_ * ·) (p.radial ?_)
  rw [radius_scale (inv_pos.mpr hr), radius_scale (inv_pos.mpr hr), h]

end StressTensor.Bump
end
