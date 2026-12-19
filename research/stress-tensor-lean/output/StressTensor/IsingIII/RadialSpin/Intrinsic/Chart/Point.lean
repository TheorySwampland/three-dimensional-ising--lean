module

public import StressTensor.IsingIII.DoubleCone.Euclidean.Identity
public import UniqueCFT.Conformal.Radial.Chart
public import UniqueCFT.Conformal.Radial.Cubic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! Point and scale formulas relating the oriented chart to k. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Matrix UniqueCFT UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.IsingIII.DoubleCone

variable {z : Point 2}

theorem chartScale_k (hz : z ≠ ex) :
    Chart.scale ((1/2 : ℝ) • k z) = (euclideanDenom z)⁻¹ := by
  have hd := euclideanDenom_pos hz
  rw [Chart.scale_eq, k_apply]
  change (1/2 * (-(2*z 0) / euclideanDenom z)) ^ 2 +
    (1/2 * ((1 - radius z ^ 2) / euclideanDenom z) + 1/2) ^ 2 +
    (1/2 * (2*z 2 / euclideanDenom z)) ^ 2 = _
  field_simp
  rw [euclideanDenom, euclidean_square]
  ring

theorem chartPoint_k (hz : z ≠ ex) :
    Chart.point ((1/2 : ℝ) • k z) = ![-z 0, -z 1, z 2] := by
  have hd := euclideanDenom_pos hz
  rw [Chart.point_apply, chartScale_k hz, inv_inv, k_apply]
  change ![euclideanDenom z * (1/2 * (-(2*z 0) / euclideanDenom z)),
    euclideanDenom z * (1/2 * ((1 - radius z ^ 2) / euclideanDenom z) + 1/2) - 1,
    euclideanDenom z * (1/2 * (2*z 2 / euclideanDenom z))] = _
  have h₀ : euclideanDenom z * (1/2 * (-(2*z 0) / euclideanDenom z)) = -z 0 := by
    field_simp
  have h₁ : euclideanDenom z * (1/2 * ((1 - radius z ^ 2) / euclideanDenom z) + 1/2) - 1 =
      -z 1 := by
    field_simp
    rw [euclideanDenom]
    ring
  have h₂ : euclideanDenom z * (1/2 * (2*z 2 / euclideanDenom z)) = z 2 := by field_simp
  rw [h₀, h₁, h₂]

def kBack (y : Point 2) : Point 2 :=
  (mirror (axis 0)).motion ((mirror (axis 1)).motion (Chart.point ((1/2 : ℝ) • y)))

theorem kBack_k (hz : z ≠ ex) : kBack (k z) = z := by
  rw [kBack, chartPoint_k hz]
  funext i
  fin_cases i <;> norm_num [mirror_axis]

theorem kBack_injective : Function.Injective kBack := by
  intro x y h
  have h₁ := (mirror (axis 1)).motion.injective ((mirror (axis 0)).motion.injective h)
  have h₂ := Kelvin.inv_bijective.injective (Chart.last.motion.injective h₁)
  exact smul_right_injective (Point 2) (show (1/2 : ℝ) ≠ 0 by norm_num)
    (Chart.first.motion.injective h₂)

theorem chartWeight_k (Δ : ℝ) (hz : z ≠ ex) :
    (2 : ℝ) ^ (Δ-3) * radius (Chart.first.motion ((1/2 : ℝ) • k z)) ^ (2*Δ-6) =
      euclideanScale z ^ (Δ-3) := by
  rw [show 2*Δ-6 = (↑(2:ℕ) : ℝ) * (Δ-3) by push_cast; ring,
    Real.rpow_natCast_mul (show 0 ≤ radius _ from Real.sqrt_nonneg _) 2,
    ← Chart.scale, chartScale_k hz, ← Real.mul_rpow zero_le_two
      (inv_nonneg.mpr (euclideanDenom_pos hz).le), ← div_eq_mul_inv, euclideanScale]

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
