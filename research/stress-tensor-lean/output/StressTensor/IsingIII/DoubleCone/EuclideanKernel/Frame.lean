module

public import StressTensor.IsingIII.DoubleCone.ComplexChart.Frame
public import StressTensor.IsingIII.DoubleCone.Euclidean.Identity

/-! The orthogonal factor of the Euclidean ball chart acts on both indices of a stress test. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

/-- Reflection in the first spatial coordinate, leaving Euclidean time unchanged. -/
def rhoMatrix : Tensor := diagonal ![1, -1, 1]

theorem rhoMatrix_orthogonal : rhoMatrix.transpose * rhoMatrix = 1 := by
  rw [rhoMatrix, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> norm_num

theorem rhoMatrix_mulVec (z : Point 2) : rhoMatrix.mulVec z = rho z := by
  funext i
  fin_cases i <;> simp [rhoMatrix, mulVec, dotProduct, Fin.sum_univ_three, rho]

theorem euclideanFrame_orthogonal {z : Point 2} (hz : z ≠ ex) :
    (euclideanFrame z).transpose * euclideanFrame z = 1 := by
  change (rhoMatrix * inversionMatrix (z - ex)).transpose *
    (rhoMatrix * inversionMatrix (z - ex)) = 1
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc rhoMatrix.transpose,
    rhoMatrix_orthogonal, one_mul, TwoPoint.reflection_orthogonal (sub_ne_zero.mpr hz)]

theorem euclideanFrame_transform (z : Point 2) (A : Tensor) :
    transform (euclideanFrame z) A = transform rhoMatrix (transform (inversionMatrix (z - ex)) A) :=
  (TwoPoint.transform_comp rhoMatrix (inversionMatrix (z - ex)) A).symm

end StressTensor.IsingIII.DoubleCone
end
