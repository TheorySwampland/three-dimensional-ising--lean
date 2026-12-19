module

public import StressTensor.TwoPoint.Geometry
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The transverse traceless projection on stress polarizations. Orthogonal
transport and scaling reduce its contraction to the first coordinate axis. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint

/-- Orthogonal projection onto the plane perpendicular to a nonzero momentum. -/
def transverse (k : Point 2) : Tensor :=
  1 - (radius k ^ 2)⁻¹ • vecMulVec k k

/-- Project both indices and remove the trace in the transverse plane. -/
def tt (k : Point 2) (D : Tensor) : Tensor :=
  transform (transverse k) D - (contract (transverse k) D / 2) • transverse k

theorem transverse_rotate {Q : Tensor} (hQ : Q.transpose * Q = 1) (k : Point 2) :
    transverse (Q *ᵥ k) = transform Q (transverse k) := by
  rw [transverse, radius_mulVec hQ, ← transform_dyad, transverse]
  simp only [transform, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul,
    Matrix.smul_mul, mul_eq_one_comm.mp hQ]

/-- Orthogonal transport acts on the momentum and both tensor indices. -/
theorem tt_rotate {Q : Tensor} (hQ : Q.transpose * Q = 1) (k : Point 2) (D : Tensor) :
    tt (Q *ᵥ k) (transform Q D) = transform Q (tt k D) := by
  have he : transverse (Q *ᵥ k) * Q = Q * transverse k := by
    rw [transverse_rotate hQ, transform, Matrix.mul_assoc _ Q.transpose, hQ, Matrix.mul_one]
  rw [tt, tt, transform_comp, he, transverse_rotate hQ, contract_transform hQ, ← transform_comp]
  simp only [transform, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem transverse_scale {r : ℝ} (hr : r ≠ 0) (k : Point 2) :
    transverse (r • k) = transverse k := by
  rw [transverse, UniqueCFT.radius_sq_eq_dotProduct, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_vecMulVec, vecMulVec_smul, smul_smul, smul_smul,
    transverse, UniqueCFT.radius_sq_eq_dotProduct]
  by_cases hk : k ⬝ᵥ k = 0
  · simp [hk]
  congr 2
  field_simp

/-- The projection only depends on the unoriented momentum line. -/
theorem tt_scale {r : ℝ} (hr : r ≠ 0) (k : Point 2) (D : Tensor) :
    tt (r • k) D = tt k D := by
  rw [tt, transverse_scale hr, tt]

theorem transverse_axis : transverse axis = diagonal ![0, 1, 1] := by
  rw [transverse, axis_radius]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [axis, Matrix.one_apply, vecMulVec_apply, diagonal_apply]

/-- The axial contraction in terms of the full contraction, the two
longitudinal rows, and their common axial entry. -/
theorem tt_axis {A D : Tensor} (hA : A.IsSymm) (htA : A.trace = 0)
    (hD : D.IsSymm) (htD : D.trace = 0) :
    contract A (tt axis D) =
      contract A D - 2 * (A 0 0 * D 0 0 + A 0 1 * D 0 1 + A 0 2 * D 0 2) +
        A 0 0 * D 0 0 / 2 := by
  have h0 (E : Tensor) (h : E.trace = 0) : E 0 0 = -(E 1 1 + E 2 2) := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] at h
    linarith only [h]
  rw [tt, transverse_axis, transform, diagonal_transpose]
  norm_num [contract, Fin.sum_univ_three, mul_diagonal, diagonal_mul, diagonal_apply,
    hA.apply 0 1, hA.apply 0 2, hD.apply 0 1, hD.apply 0 2]
  rw [h0 A htA, h0 D htD]
  ring

end StressTensor.IsingIII.Covariance
end
