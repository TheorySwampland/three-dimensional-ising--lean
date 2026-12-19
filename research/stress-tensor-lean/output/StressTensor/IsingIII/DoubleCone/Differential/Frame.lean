module

public import StressTensor.IsingIII.DoubleCone.Differential.Smooth
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The linear reflection of the first spatial coordinate conjugates
the two charts. Each normalized frame is a product of two reflections. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped ContDiff Matrix.Norms.Elementwise

variable {z : Point 2}

namespace Differential

def reflection : Tensor := diagonal (fun i => if i = 1 then -1 else 1)

def offset (z : Point 2) : Point 2 := ![z 0, z 1 - 1, z 2]

def dual (z : Point 2) : Point 2 :=
  fun i => if i = 0 then -(offset z i) else offset z i

theorem dual_offset (z : Point 2) : dual z ⬝ᵥ offset z = d z := by
  rw [dotProduct, Fin.sum_univ_three]
  norm_num [dual, offset, d]
  ring

theorem reflection_apply (v : Point 2) : reflection.mulVec v = rho v := by
  funext i
  fin_cases i <;> norm_num [reflection, rho, mulVec_diagonal]

theorem det_reflection : reflection.det = -1 := by
  norm_num [reflection, det_diagonal, Fin.prod_univ_three]

theorem d_reflected (z : Point 2) : d (rho z) = dInv z := by
  simp [d, dInv, rho, sub_neg_eq_add]

theorem g_reflected (z : Point 2) : rho (g (rho z)) = gInv z := by
  rw [g, d_reflected]
  funext i
  fin_cases i <;> norm_num [gInv, rho]
  ring

theorem normalized (z : Point 2) :
    L z = reflection * (1 + vecMulVec ((-scale z) • offset z) (dual z)) := by
  ext i j
  rw [reflection, diagonal_mul, Matrix.add_apply, Matrix.one_apply, vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul]
  simp only [L, of_apply, offset, dual, scale]
  ring

theorem normalized_inv (z : Point 2) :
    LInv z = reflection * L (rho z) * reflection := by
  ext i j
  rw [reflection, mul_diagonal, diagonal_mul]
  rfl

end Differential

open Differential

/-- The determinant lemma gives −1 for the Lorentzian reflection.
The spatial reflection restores the orientation. -/
theorem det_L (hz : 0 < d z) : (L z).det = 1 := by
  rw [normalized, det_mul, det_reflection, vecMulVec_eq Unit,
    det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, dual_offset, smul_eq_mul,
    scale, neg_mul (2 / d z), div_mul_cancel₀ _ hz.ne']
  norm_num

theorem det_LInv (hz : 0 < dInv z) : (LInv z).det = 1 := by
  have hr : 0 < d (rho z) := by rwa [d_reflected]
  rw [normalized_inv, det_mul, det_mul, det_reflection, det_L hr]
  norm_num

theorem abs_det_L (hz : 0 < d z) : |(L z).det| = 1 := by rw [det_L hz, abs_one]

theorem abs_det_LInv (hz : 0 < dInv z) : |(LInv z).det| = 1 := by rw [det_LInv hz, abs_one]

end StressTensor.IsingIII.DoubleCone
end
