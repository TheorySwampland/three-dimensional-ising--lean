module

public import StressTensor.IsingIII.TTT.BasisKernel.Basic

/-! The projected polynomial is linear in each test. Its middle slot
is packaged as a linear map for use in the divergence calculation. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.BasisKernel

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

private theorem st_add (A B : Tensor) : st (A + B) = st A + st B := by
  simp only [st, tensor_polar, transpose_add, trace_add]
  module

private theorem st_smul (r : ℝ) (A : Tensor) : st (r • A) = r • st A := by
  simp only [st, tensor_polar, transpose_smul, trace_smul, smul_eq_mul]
  module

private theorem contract_add₁ (A B C : Tensor) :
    contract (A + B) C = contract A C + contract B C := by
  simp only [contract_eq_trace, Matrix.add_mul, trace_add]

private theorem contract_add₂ (A B C : Tensor) :
    contract A (B + C) = contract A B + contract A C := by
  simp only [contract_eq_trace, transpose_add, Matrix.mul_add, trace_add]

private theorem contract_smul₁ (r : ℝ) (A B : Tensor) : contract (r • A) B = r * contract A B := by
  simp only [contract_eq_trace, Matrix.smul_mul, trace_smul, smul_eq_mul]

private theorem contract_smul₂ (r : ℝ) (A B : Tensor) : contract A (r • B) = r * contract A B := by
  simp only [contract_eq_trace, transpose_smul, Matrix.mul_smul, trace_smul, smul_eq_mul]

private theorem scalar_add (R A B : Tensor) : scalar R (A + B) = scalar R A + scalar R B := by
  rw [scalar, st_add, contract_add₂]
  rfl

private theorem vector_add (R A B : Tensor) : vector R (A + B) = vector R A + vector R B := by
  simp only [vector, st_add, Matrix.mul_add, Matrix.add_mul]

private theorem block_add (R A B : Tensor) : block R (A + B) = block R A + block R B := by
  simp only [block, st_add, scalar_add, Matrix.mul_add, Matrix.add_mul, add_div, add_smul]
  abel

private theorem scalar_smul (r : ℝ) (R A : Tensor) : scalar R (r • A) = r * scalar R A := by
  rw [scalar, st_smul, contract_smul₂]
  rfl

private theorem vector_smul (r : ℝ) (R A : Tensor) : vector R (r • A) = r • vector R A := by
  simp only [vector, st_smul, Matrix.mul_smul, Matrix.smul_mul]

private theorem block_smul (r : ℝ) (R A : Tensor) : block R (r • A) = r • block R A := by
  simp only [block, st_smul, scalar_smul, Matrix.mul_smul, Matrix.smul_mul,
    smul_add, smul_smul, mul_div_assoc]

theorem shape_add₂ (p q : ℝ) (R A B D C : Tensor) :
    shape p q R A (B + D) C = shape p q R A B C + shape p q R A D C := by
  simp only [shape, vectorPair, blockPair, mixed, scalar_add, vector_add, block_add,
    Matrix.add_mul, Matrix.mul_add, contract_add₁, contract_add₂]
  ring

theorem shape_smul₂ (p q r : ℝ) (R A B C : Tensor) :
    shape p q R A (r • B) C = r * shape p q R A B C := by
  simp only [shape, vectorPair, blockPair, mixed, scalar_smul, vector_smul, block_smul,
    Matrix.smul_mul, Matrix.mul_smul, contract_smul₁, contract_smul₂]
  ring

/-- The middle stress, with the other two tests fixed. -/
def shapeSlot (p q : ℝ) (R A C : Tensor) : Tensor →ₗ[ℝ] ℝ where
  toFun B := shape p q R A B C
  map_add' B D := shape_add₂ p q R A B D C
  map_smul' r B := shape_smul₂ p q r R A B C

theorem shapeSlot_apply (p q : ℝ) (R A B C : Tensor) :
    shapeSlot p q R A C B = shape p q R A B C := rfl

theorem shape_middle_transpose (p q : ℝ) (R A B C : Tensor) :
    shape p q R A B.transpose C = shape p q R A B C := by
  have ht : st B.transpose = st B := by
    rw [st, st, tensor_polar, tensor_polar, transpose_transpose, trace_transpose, add_comm]
  simp only [shape, vectorPair, blockPair, mixed, vector, block, scalar, ht]

theorem shape_middle_one (p q : ℝ) (R A C : Tensor) : shape p q R A 1 C = 0 := by
  have h : st (1 : Tensor) = st 0 := by
    simp only [st, tensor_polar, transpose_one, trace_one, Fintype.card_fin,
      transpose_zero, trace_zero]
    rw [← two_smul ℝ (1 : Tensor), smul_smul]
    norm_num
  have he : shape p q R A 1 C = shape p q R A 0 C := by
    simp only [shape, vectorPair, blockPair, mixed, vector, block, scalar, h]
  rw [he, ← shapeSlot_apply, map_zero]

end StressTensor.IsingIII.TTT.BasisKernel
end
