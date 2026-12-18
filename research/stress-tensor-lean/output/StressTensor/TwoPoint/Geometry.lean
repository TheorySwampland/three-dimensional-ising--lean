module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Normalization
public import UniqueCFT.Field.TwoPointGeometry
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Orthogonal actions on stress polarizations. Throughout these calculations
the length is the Euclidean radius, not the Pi-space norm. -/

@[expose] public section
noncomputable section
namespace StressTensor.TwoPoint

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT (radius_sq_eq_dotProduct radius_pos_of_ne)

/-- First coordinate vector, used only to choose a reference pair. -/
def axis : Point 2 := ![1, 0, 0]

theorem axis_radius : radius axis = 1 := by norm_num [radius, axis, Fin.sum_univ_succ]

theorem axis_ne : axis ≠ 0 := by
  intro h
  have hx := congrFun h 0
  norm_num [axis] at hx

theorem axis_dot (v : Point 2) : axis ⬝ᵥ v = v 0 := by
  simp [axis, dotProduct, Fin.sum_univ_succ]

theorem transform_comp (P Q A : Tensor) :
    transform P (transform Q A) = transform (P * Q) A := by
  simp only [transform, transpose_mul, Matrix.mul_assoc]

theorem transform_id (A : Tensor) : transform 1 A = A := by simp [transform]

theorem transform_cancel {Q : Tensor} (hQ : Q.transpose * Q = 1) (A : Tensor) :
    transform Q.transpose (transform Q A) = A := by
  rw [transform_comp, hQ, transform_id]

theorem transform_symm (Q : Tensor) {A : Tensor} (hA : A.IsSymm) : (transform Q A).IsSymm := by
  change (transform Q A).transpose = _
  simp only [transform, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]

theorem transform_trace {Q : Tensor} (hQ : Q.transpose * Q = 1) (A : Tensor) :
    (transform Q A).trace = A.trace := by
  rw [transform, trace_mul_cycle, hQ, one_mul]

theorem transform_dyad (Q : Tensor) (u : Point 2) :
    transform Q (vecMulVec u u) = vecMulVec (Q *ᵥ u) (Q *ᵥ u) := by
  rw [transform, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

theorem contract_eq_trace (A B : Tensor) : contract A B = (A * B.transpose).trace := by
  simp only [contract, Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply]

theorem contract_transform {Q : Tensor} (hQ : Q.transpose * Q = 1) (A B : Tensor) :
    contract (transform Q A) (transform Q B) = contract A B := by
  rw [contract_eq_trace, contract_eq_trace, transform, transform, transpose_mul,
    transpose_mul, transpose_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc (Q * A), hQ,
    mul_one, ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc, hQ, one_mul]

theorem radius_mulVec {Q : Tensor} (hQ : Q.transpose * Q = 1) (u : Point 2) :
    radius (Q *ᵥ u) = radius u := by
  apply (sq_eq_sq₀ (show 0 ≤ radius (Q *ᵥ u) from Real.sqrt_nonneg _)
    (show 0 ≤ radius u from Real.sqrt_nonneg _)).mp
  rw [radius_sq_eq_dotProduct, radius_sq_eq_dotProduct, dotProduct_mulVec,
    ← mulVec_transpose, mulVec_mulVec, hQ, one_mulVec]

theorem reflection_symm (u : Point 2) : (inversionMatrix u).transpose = inversionMatrix u := by
  simp [inversionMatrix, transpose_vecMulVec]

theorem reflection_apply (u v : Point 2) :
    inversionMatrix u *ᵥ v = v - ((2 / radius u ^ 2) * (u ⬝ᵥ v)) • u := by
  rw [inversionMatrix, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul]
  ring

theorem reflection_sq {u : Point 2} (hu : u ≠ 0) :
    inversionMatrix u * inversionMatrix u = 1 := by
  have hr := (radius_pos_of_ne u hu).ne'
  rw [Matrix.ext_iff_mulVec]
  intro x
  rw [← mulVec_mulVec, reflection_apply, reflection_apply, one_mulVec,
    dotProduct_sub, dotProduct_smul, ← radius_sq_eq_dotProduct, smul_eq_mul]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem reflection_orthogonal {u : Point 2} (hu : u ≠ 0) :
    (inversionMatrix u).transpose * inversionMatrix u = 1 := by
  rw [reflection_symm, reflection_sq hu]

theorem reflection_transform {u : Point 2} (hu : u ≠ 0) (A : Tensor) :
    transform (inversionMatrix u) (transform (inversionMatrix u) A) = A := by
  rw [transform_comp, reflection_sq hu, transform_id]

theorem reflection_rotate {Q : Tensor} (hQ : Q.transpose * Q = 1) (u : Point 2) :
    inversionMatrix (Q *ᵥ u) * Q = Q * inversionMatrix u := by
  rw [inversionMatrix, radius_mulVec hQ, ← transform_dyad, transform, inversionMatrix,
    sub_mul, one_mul, Matrix.smul_mul, Matrix.mul_assoc _ Q.transpose, hQ, mul_one,
    mul_sub, mul_one, Matrix.mul_smul]

theorem reflection_transport {Q : Tensor} (hQ : Q.transpose * Q = 1)
    (u : Point 2) (B : Tensor) :
    transform (inversionMatrix (Q *ᵥ u)) (transform Q B) =
      transform Q (transform (inversionMatrix u) B) := by
  rw [transform_comp, transform_comp, reflection_rotate hQ]

theorem reflection_scale {r : ℝ} (hr : r ≠ 0) (u : Point 2) :
    inversionMatrix (r • u) = inversionMatrix u := by
  rw [inversionMatrix, radius_sq_eq_dotProduct, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_vecMulVec, vecMulVec_smul, smul_smul, smul_smul,
    inversionMatrix, radius_sq_eq_dotProduct]
  by_cases hu : u ⬝ᵥ u = 0
  · simp [hu]
  congr 2
  field_simp

end StressTensor.TwoPoint
end
