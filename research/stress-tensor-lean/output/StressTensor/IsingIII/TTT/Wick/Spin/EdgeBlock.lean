module

public import StressTensor.IsingIII.TTT.Wick.Spin.Slope

/-! The four label blocks of the endpoint transformation. First-order
rows contain the derivative of the spin frame as well as the transported
directional derivative. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Spin

open Matrix QFTInfra.Foundation Filter
open scoped Topology

/-- Direction in the original coordinates for one transformed derivative. -/
def frameVector (D : Frame) (i : Index) : Point 2 :=
  D.scale • D.Q.transpose.mulVec (Pi.single i 1)

def weighted (v : Point 2) (F : Index → SpinMatrix) : SpinMatrix :=
  ∑ i, (v i : ℂ) • F i

theorem weighted_single (i : Index) (F : Index → SpinMatrix) :
    weighted (Pi.single i 1) F = F i := by
  simp [weighted, Pi.single_apply]

theorem edge_left_none (D : Frame) (L : Blocks) (b : Port) :
    (matrix D * L) none b = D.U * L none b := by
  simp only [Matrix.mul_apply, Fintype.sum_option, matrix, Matrix.of_apply,
    Matrix.zero_mul, Finset.sum_const_zero, add_zero]

theorem edge_right_none (D : Frame) (L : Blocks) (a : Port) :
    (L * (matrix D).transpose) a none = L a none * D.U := by
  simp only [Matrix.mul_apply, Fintype.sum_option, matrix, Matrix.of_apply, transpose_apply,
    Matrix.mul_zero, Finset.sum_const_zero, add_zero]

theorem edge_left_some (D : Frame) (L : Blocks) (i : Index) (b : Port) :
    (matrix D * L) (some i) b =
      D.dU i * L none b + D.U * weighted (frameVector D i) (fun j => L (some j) b) := by
  rw [Matrix.mul_apply, Fintype.sum_option]
  simp only [matrix, Matrix.of_apply, frameVector, mulVec_single_one, weighted,
    Pi.smul_apply, smul_eq_mul, col_apply, transpose_apply,
    Matrix.smul_mul, Matrix.mul_sum, Matrix.mul_smul]

theorem edge_right_some (D : Frame) (L : Blocks) (i : Index) (a : Port) :
    (L * (matrix D).transpose) a (some i) =
      L a none * D.dU i + weighted (frameVector D i) (fun j => L a (some j)) * D.U := by
  rw [Matrix.mul_apply, Fintype.sum_option]
  simp only [matrix, Matrix.of_apply, frameVector, mulVec_single_one, weighted,
    Pi.smul_apply, smul_eq_mul, col_apply, transpose_apply,
    Matrix.mul_smul, Matrix.sum_mul, Matrix.smul_mul]

/-- The right block matrix can stay fixed while the left endpoint varies. -/
theorem slope_right_blocks {A : ℝ → Blocks} {L : Blocks} {v : Point 2}
    (h : ∀ b, Slope (fun t => A t none b) (weighted v fun i => L (some i) b))
    (R : Blocks) (b : Port) :
    Slope (fun t => (A t * R) none b)
      (weighted v fun i => (L * R) (some i) b) := by
  have he := slope_sum fun k => slope_mul_const (h k) (R k b)
  simp only [weighted, Matrix.sum_mul, Matrix.smul_mul] at he
  simp only [Matrix.mul_apply, weighted, Finset.smul_sum]
  rw [Finset.sum_comm (f := fun i k => (v i : ℂ) • (L (some i) k * R k b))]
  exact he

end StressTensor.IsingIII.TTT.Wick.Spin
end
