module

public import StressTensor.IsingIII.TTT.Wick.Spin.VertexColumn

/-! Spin-frame covariance at a Majorana vertex. The block transpose
only exchanges derivative ports, so all Pauli products retain their order. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Spin

open Matrix
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {D : Frame} {a : ℝ}

private theorem block_sum (M : Blocks) (A : Tensor) (x y : Port) :
    (M.transpose * vertex A * M) x y =
      ∑ j : Index, (M none x * column A j * M (some j) y -
        M (some j) x * column A j * M none y) := by
  have hl : (M.transpose * vertex A) x none = -(∑ j, M (some j) x * column A j) := by
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [transpose_apply, vertex, Matrix.of_apply, mul_zero, zero_add, mul_neg,
      Finset.sum_neg_distrib]
  have hr (j : Index) : (M.transpose * vertex A) x (some j) = M none x * column A j := by
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [transpose_apply, vertex, Matrix.of_apply, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Matrix.mul_apply, Fintype.sum_option, hl, neg_mul, Finset.sum_mul,
    Finset.sum_sub_distrib, sub_eq_add_neg, add_comm]
  simp only [hr]

private theorem derivative_cancel (h : Regular D a) (A : Tensor) :
    (∑ j : Index, (D.U * column A j * D.dU j - D.dU j * column A j * D.U)) = 0 := by
  obtain ⟨c, b, hb⟩ := h.2.2
  have he (j : Index) :
      D.U * column A j * D.dU j - D.dU j * column A j * D.U =
        c • (D.U * (column A j * pauli j) - (pauli j * column A j) * D.U) := by
    rw [hb]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      add_sub_add_right_eq_sub, smul_sub, Matrix.mul_assoc]
  simp only [he, ← Finset.smul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    (column_cancel A).1, (column_cancel A).2, mul_zero, zero_mul, sub_zero, smul_zero]

/-- The derivative-free block vanishes by the two Clifford contractions.
Each nonzero block acquires exactly one differential scale. -/
theorem vertex_act (h : Regular D a) (A : Tensor) :
    (matrix D).transpose * vertex (transform D.Q A) * matrix D =
      ((a * D.scale : ℝ) : ℂ) • vertex A := by
  ext x y : 1
  rw [block_sum, Matrix.smul_apply]
  cases x <;> cases y
  · simpa only [matrix, vertex, Matrix.of_apply, smul_zero] using
      derivative_cancel h (transform D.Q A)
  · simp only [matrix, vertex, Matrix.of_apply, mul_zero, sub_zero, Matrix.mul_smul,
      column_act h]
  · simp only [matrix, vertex, Matrix.of_apply, zero_mul, zero_sub, Matrix.smul_mul,
      Finset.sum_neg_distrib, column_act h, smul_neg]
  · simp only [matrix, vertex, Matrix.of_apply, zero_mul, mul_zero, sub_zero,
      Finset.sum_const_zero, smul_zero]

end StressTensor.IsingIII.TTT.Wick.Spin
end
