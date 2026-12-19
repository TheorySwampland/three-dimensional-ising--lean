module

public import StressTensor.IsingIII.TTT.BasisKernel.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Orthogonal changes of frame preserve the projected polynomial.
The three polarization slots are symmetric for every matrix parameter. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.BasisKernel

open Matrix
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint

variable {Q : Tensor}

theorem transform_mul (hQ : Q.transpose * Q = 1) (A B : Tensor) :
    transform Q (A * B) = transform Q A * transform Q B := by
  simp only [transform, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Q.transpose Q, hQ, Matrix.one_mul]

theorem transform_one (hQ : Q.transpose * Q = 1) : transform Q 1 = 1 := by
  rw [transform, Matrix.mul_one, mul_eq_one_symm hQ]

theorem transform_sub (Q A B : Tensor) :
    transform Q (A - B) = transform Q A - transform Q B := by
  rw [transform, Matrix.mul_sub, Matrix.sub_mul, transform, transform]

theorem transform_transpose (Q A : Tensor) :
    transform Q A.transpose = (transform Q A).transpose := by
  simp only [transform, transpose_mul, transpose_transpose, Matrix.mul_assoc]

theorem st_transform (hQ : Q.transpose * Q = 1) (A : Tensor) :
    st (transform Q A) = transform Q (st A) := by
  simp only [st, tensor_polar, transform_sub, transform_smul, transform_add,
    transform_transpose, transform_one hQ, transform_trace hQ]

theorem proj_transform (hQ : Q.transpose * Q = 1) (R : Tensor) :
    proj (transform Q R) = transform Q (proj R) := by
  rw [proj, proj, transform_smul, transform_sub, transform_one hQ]

theorem plane_transform (hQ : Q.transpose * Q = 1) (R : Tensor) :
    plane (transform Q R) = transform Q (plane R) := by
  rw [plane, plane, transform_sub, transform_one hQ, proj_transform hQ]

theorem scalar_transform (hQ : Q.transpose * Q = 1) (R A : Tensor) :
    scalar (transform Q R) (transform Q A) = scalar R A := by
  rw [scalar, proj_transform hQ, st_transform hQ, contract_transform hQ, scalar]

theorem vector_transform (hQ : Q.transpose * Q = 1) (R A : Tensor) :
    vector (transform Q R) (transform Q A) = transform Q (vector R A) := by
  simp only [vector, plane_transform hQ, st_transform hQ, proj_transform hQ, transform_mul hQ]

theorem block_transform (hQ : Q.transpose * Q = 1) (R A : Tensor) :
    block (transform Q R) (transform Q A) = transform Q (block R A) := by
  simp only [block, plane_transform hQ, st_transform hQ, scalar_transform hQ,
    transform_add, transform_smul, transform_mul hQ]

/-- The polynomial depends only on contractions, including under a
simultaneous reversal of the orthogonal frame. -/
theorem shape_equiv (p q : ℝ) {Q : Tensor} (hQ : Q.transpose * Q = 1) (R A B C : Tensor) :
    shape p q (transform Q R) (transform Q A) (transform Q B) (transform Q C) =
      shape p q R A B C := by
  simp only [shape, vectorPair, blockPair, mixed, vector_transform hQ, block_transform hQ,
    scalar_transform hQ, ← transform_mul hQ, contract_transform hQ]

private theorem contract_comm (A B : Tensor) : contract A B = contract B A := by
  simp only [contract, mul_comm]

private theorem mixed_swap (R A B C : Tensor) : mixed R A B C = mixed R A C B := by
  rw [mixed, mixed, add_comm]

theorem shape_swap₁₂ (p q : ℝ) (R A B C : Tensor) :
    shape p q R B A C = shape p q R A B C := by
  simp only [shape, vectorPair, blockPair, contract_comm, mixed_swap]
  ring

theorem shape_swap₁₃ (p q : ℝ) (R A B C : Tensor) :
    shape p q R C B A = shape p q R A B C := by
  simp only [shape, vectorPair, blockPair, contract_comm, mixed_swap]
  ring

theorem shape_swap₂₃ (p q : ℝ) (R A B C : Tensor) :
    shape p q R A C B = shape p q R A B C := by
  rw [shape_swap₁₂ p q R C A B, shape_swap₁₃ p q R B A C, shape_swap₁₂]

end StressTensor.IsingIII.TTT.BasisKernel
end
