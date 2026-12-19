module

public import StressTensor.IsingIII.DoubleCone.Basic
public import UniqueCFT.Conformal.Kelvin.Test

/-! The Euclidean charts h and k intertwine ball inversion with
spatial and time reflection, respectively. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

/-- The pole of the ball chart, on the first spatial axis. -/
def ex : Point 2 := ![0, 1, 0]

variable {z : Point 2}

theorem euclidean_square (z : Point 2) :
    radius z ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
  rw [radius_sq_eq_dotProduct, dotProduct, Fin.sum_univ_three]
  ring

theorem radius_ex : radius ex = 1 := by
  norm_num [radius, ex, Fin.sum_univ_succ]

theorem euclideanDenom_eq (z : Point 2) : euclideanDenom z = radius (z - ex) ^ 2 := by
  simp only [euclideanDenom, euclidean_square, Pi.sub_apply]
  norm_num [ex]
  ring

theorem euclideanDenom_pos (hz : z ≠ ex) : 0 < euclideanDenom z := by
  rw [euclideanDenom_eq]
  exact sq_pos_of_pos (radius_pos_of_ne _ (sub_ne_zero.mpr hz))

theorem euclideanScale_pos (hz : z ≠ ex) : 0 < euclideanScale z :=
  div_pos zero_lt_two (euclideanDenom_pos hz)

/-- Invert around ex, reflect the spatial axis, dilate and translate. -/
theorem h_kelvin (hz : z ≠ ex) :
    h z = (2 : ℝ) • rho (Kelvin.inv (z - ex)) - ex := by
  have hd := euclideanDenom_pos hz
  rw [Kelvin.inv, ← euclideanDenom_eq]
  funext i
  fin_cases i <;> norm_num [h, rho, ex] <;> field_simp
  · rfl
  · rw [show vecHead (vecTail z) = z 1 from rfl]
    unfold euclideanDenom
    ring
  · rfl

theorem euclideanDenom_theta (z : Point 2) : euclideanDenom (theta z) = euclideanDenom z := by
  simp [euclideanDenom, euclidean_square, theta]

theorem euclideanScale_theta (z : Point 2) : euclideanScale (theta z) = euclideanScale z := by
  rw [euclideanScale, euclideanDenom_theta, euclideanScale]

theorem h_theta (z : Point 2) : h (theta z) = theta (h z) := by
  have hs : radius (theta z) ^ 2 = radius z ^ 2 := by simp [euclidean_square, theta]
  rw [h, euclideanDenom_theta, hs]
  simp [theta, h, neg_div]

theorem euclideanDenom_inv (hn : z ≠ 0) :
    euclideanDenom (Kelvin.inv z) = euclideanDenom z / radius z ^ 2 := by
  have hp := radius_pos_of_ne _ hn
  rw [euclideanDenom, Kelvin.radius_inv hn, Kelvin.inv, Pi.smul_apply, smul_eq_mul, euclideanDenom]
  field_simp
  ring

theorem euclideanScale_inv (hn : z ≠ 0) :
    euclideanScale (Kelvin.inv z) = radius z ^ 2 * euclideanScale z := by
  rw [euclideanScale, euclideanDenom_inv hn, euclideanScale, div_div_eq_mul_div]
  ring

theorem h_inv (hn : z ≠ 0) (hz : z ≠ ex) : h (Kelvin.inv z) = rho (h z) := by
  have hp := radius_pos_of_ne _ hn
  have hd := euclideanDenom_pos hz
  rw [h, euclideanDenom_inv hn, Kelvin.radius_inv hn, Kelvin.inv]
  funext i
  fin_cases i <;> norm_num [rho, h] <;> field_simp
  ring

theorem k_inv (hn : z ≠ 0) (hz : z ≠ ex) : k (Kelvin.inv z) = theta (k z) := by
  rw [k, h_inv hn hz]
  simp [k, rho, theta]

end StressTensor.IsingIII.DoubleCone
end
