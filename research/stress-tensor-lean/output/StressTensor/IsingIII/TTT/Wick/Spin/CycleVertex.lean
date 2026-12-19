module

public import StressTensor.IsingIII.TTT.Wick.Spin.Frame

/-! Reading a vertex in a product of matrix blocks inserts the difference
of its outgoing and incoming derivatives, with the matrix order unchanged. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Spin

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick

private theorem column_trace (A : Tensor) (j : Index) (U V : SpinMatrix) :
    (U * column A j * V).trace.re =
      ∑ i, project A i j / 2 * (U * pauli i * V).trace.re := by
  simp only [column, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    trace_sum, Complex.re_sum, trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- In the block sum the row carries the incoming label. Only the
two blocks with a single derivative label contribute. -/
theorem vertex_sum (A : Tensor) (L R : Port → Port → SpinMatrix)
    (F : SpinMatrix → Word → Word → ℝ)
    (he : ∀ U a b, (L a b * U * R a b).trace.re = F U (word b) (word a)) :
    (∑ a : Port, ∑ b : Port, (L a b * vertex A a b * R a b).trace.re) = spinVertex A F := by
  have hs (i : Index) : slash (Pi.single i 1) = pauli i := rfl
  simp only [Port, Fintype.sum_option, vertex, Matrix.of_apply, Matrix.mul_zero, Matrix.zero_mul,
    trace_zero, Complex.zero_re, Finset.sum_const_zero, zero_add, add_zero, Matrix.mul_neg,
    Matrix.neg_mul, trace_neg, Complex.neg_re, column_trace]
  simp only [he, word]
  rw [spinVertex, Finset.sum_comm (f := fun i j =>
    project A i j / 2 * (F (slash (Pi.single i 1)) [j] [] - F (slash (Pi.single i 1)) [] [j]))]
  simp only [hs, mul_sub, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [sub_eq_add_neg]

/-- Reading the leftmost vertex in a closed block product. -/
theorem vertex_read (A : Tensor) (M : Blocks) (F : SpinMatrix → Word → Word → ℝ)
    (he : ∀ U a b, (U * M b a).trace.re = F U (word b) (word a)) :
    readTrace (vertex A * M) = spinVertex A F := by
  have hv := vertex_sum A (fun _ _ => 1) (fun a b => M b a) F
    (fun U a b => by rw [Matrix.one_mul]; exact he U a b)
  simp only [Matrix.one_mul] at hv
  change (∑ a, (vertex A * M) a a).trace.re = _
  simp only [Matrix.mul_apply, trace_sum, Complex.re_sum]
  exact hv

/-- Reading a vertex between two lines inside an open chain. -/
theorem vertex_insert (U : SpinMatrix) (A : Tensor) (M N : Blocks) (i j : Port)
    (F : SpinMatrix → Word → Word → ℝ)
    (he : ∀ V a b, (U * M i a * V * N b j).trace.re = F V (word b) (word a)) :
    (U * (M * (vertex A * N)) i j).trace.re = spinVertex A F := by
  have hv := vertex_sum A (fun a _ => U * M i a) (fun _ b => N b j) F he
  simp only [Matrix.mul_apply, Finset.mul_sum, trace_sum, Complex.re_sum]
  simpa only [Matrix.mul_assoc] using hv

end StressTensor.IsingIII.TTT.Wick.Spin
end
