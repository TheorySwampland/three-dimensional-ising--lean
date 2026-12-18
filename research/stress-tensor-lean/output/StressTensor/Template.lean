module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Lattice

/-! Exact identities of the one-ring observable. The centering argument
using lattice symmetries is independent of this pointwise algebra. -/

@[expose] public section
noncomputable section
namespace StressTensor

open MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable (ℓ : ℝ × ℝ) (σ : SpinConfiguration) (x : Site) (i j : Fin 3)

theorem face_swap : faceDifference σ x i j = faceDifference σ x j i := by
  unfold faceDifference
  rw [add_right_comm x, mul_comm (spinValue σ (x + Pi.single i 1))]

theorem average_swap : faceAverage σ x i j = faceAverage σ x j i := by
  simp only [faceAverage, face_swap σ _ i j,
    sub_right_comm x (Pi.single i (1 : ℤ)) (Pi.single j (1 : ℤ))]
  ring

theorem tensor_entry_swap : latticeTensor ℓ σ x i j = latticeTensor ℓ σ x j i := by
  by_cases h : i = j
  · rw [h]
  simp only [latticeTensor, Matrix.of_apply, ite_eq_right h, ite_eq_right (Ne.symm h)]
  rw [average_swap σ x i j]

theorem tensor_symmetric : (latticeTensor ℓ σ x).IsSymm := by
  ext i j
  exact tensor_entry_swap ℓ σ x j i

theorem tensor_trace : (latticeTensor ℓ σ x).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, latticeTensor, Matrix.of_apply, ite_true,
    Fin.sum_univ_three]
  ring

@[simp] theorem flip_spin : spinValue (fun y => !(σ y)) x = -spinValue σ x := by
  cases h : σ x <;> simp [spinValue, h]

@[simp] theorem flip_bond : bond (fun y => !(σ y)) x i = bond σ x i := by
  simp only [bond, flip_spin]
  ring

@[simp] theorem flip_face : faceDifference (fun y => !(σ y)) x i j = faceDifference σ x i j := by
  simp only [faceDifference, flip_spin, neg_mul_neg]

theorem tensor_even : latticeTensor ℓ (fun y => !(σ y)) x = latticeTensor ℓ σ x := by
  ext i j
  simp only [latticeTensor, Matrix.of_apply, flip_bond, faceAverage, flip_face]

theorem contract_comm (A B : Tensor) : contract A B = contract B A := by
  simp only [contract, mul_comm]

theorem contract_one (A : Tensor) : contract 1 A = A.trace := by
  simp [contract, Matrix.one_apply, Matrix.trace, ite_mul]

theorem contract_transpose (A : Tensor) :
    contract A.transpose (latticeTensor ℓ σ x) = contract A (latticeTensor ℓ σ x) := by
  unfold contract
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.transpose_apply, tensor_entry_swap ℓ σ x v u]

theorem contract_smul_left (c : ℝ) (A B : Tensor) :
    contract (c • A) B = c * contract A B := by
  simp only [contract, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem contract_sub_left (A B C : Tensor) :
    contract (A - B) C = contract A C - contract B C := by
  simp only [contract, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem contract_single (A : Tensor) (c : ℝ) :
    contract (Matrix.single i j c) A = c * A i j := by
  simp [contract, Matrix.single_apply, ite_mul, ite_and, Finset.sum_ite_irrel]

theorem contract_trace_part (c : ℝ) :
    contract (latticeTensor ℓ σ x) (c • (1 : Tensor)) = 0 := by
  rw [contract_comm, contract_smul_left, contract_one, tensor_trace, mul_zero]

theorem contract_traceless_part (A : Tensor) :
    contract (latticeTensor ℓ σ x) (A - (A.trace / 3) • (1 : Tensor)) =
      contract (latticeTensor ℓ σ x) A := by
  rw [contract_comm, contract_sub_left, contract_smul_left, contract_one, tensor_trace,
    mul_zero, sub_zero, contract_comm]

@[fun_prop] theorem continuous_spin (x : Site) :
    Continuous (fun σ : SpinConfiguration => spinValue σ x) :=
  (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℝ) else -1)).comp
    (continuous_apply x)

@[fun_prop] theorem continuous_bond :
    Continuous (fun σ : SpinConfiguration => bond σ x i) := by
  unfold bond
  fun_prop

@[fun_prop] theorem continuous_face :
    Continuous (fun σ : SpinConfiguration => faceDifference σ x i j) := by
  unfold faceDifference
  fun_prop

@[fun_prop] theorem continuous_average :
    Continuous (fun σ : SpinConfiguration => faceAverage σ x i j) := by
  unfold faceAverage
  fun_prop

@[fun_prop] theorem continuous_entry :
    Continuous (fun σ : SpinConfiguration => latticeTensor ℓ σ x i j) := by
  by_cases h : i = j <;> simp only [latticeTensor, Matrix.of_apply, h, ite_true, ite_false] <;>
    fun_prop

@[fun_prop] theorem continuous_contract (A : Tensor) :
    Continuous (fun σ : SpinConfiguration => contract A (latticeTensor ℓ σ x)) := by
  unfold contract
  fun_prop

end StressTensor
end
