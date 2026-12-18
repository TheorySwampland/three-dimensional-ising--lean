module

public import StressTensor.TwoPoint.Geometry

/-! Averaging over the two transverse sign changes and a coordinate
interchange computes an invariant functional on traceless tests. -/

@[expose] public section
noncomputable section
namespace StressTensor.TwoPoint

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT (radius_sq_eq_dotProduct radius_pos_of_ne)

private def signs (b c : ℝ) : Tensor := diagonal ![1,b,c]

private theorem signs_orthogonal {b c : ℝ} (hb : b * b = 1) (hc : c * c = 1) :
    (signs b c).transpose * signs b c = 1 := by
  rw [signs, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp [hb, hc]

private theorem signs_axis (b c : ℝ) : signs b c *ᵥ axis = axis := by
  funext i
  rw [signs, mulVec_diagonal]
  fin_cases i <;> simp [axis]

private theorem signs_average (A : Tensor) :
    A + transform (signs (-1) 1) A + transform (signs 1 (-1)) A +
      transform (signs (-1) (-1)) A = (4 : ℝ) • diagonal A.diag := by
  ext i j
  simp only [signs, transform, diagonal_transpose, Matrix.add_apply, mul_diagonal, diagonal_mul,
    Matrix.smul_apply, smul_eq_mul, diagonal_apply, diag_apply]
  fin_cases i <;> fin_cases j <;> norm_num <;> ring

private def interchange : Tensor := !![1,0,0; 0,0,1; 0,1,0]

private theorem interchange_orthogonal : interchange.transpose * interchange = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [interchange, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private theorem interchange_axis : interchange *ᵥ axis = axis := by
  funext i
  fin_cases i <;> norm_num [interchange, axis, mulVec, dotProduct, Fin.sum_univ_succ]

private theorem interchange_average (A : Tensor) (hA : A.trace = 0) :
    diagonal A.diag + transform interchange (diagonal A.diag) =
      A 0 0 • diagonal ![2, -1, -1] := by
  norm_num [Matrix.trace, Fin.sum_univ_succ] at hA
  ext i j
  simp only [transform, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Fin.sum_univ_succ, transpose_apply, diagonal_apply, diag_apply]
  fin_cases i <;> fin_cases j <;> norm_num [interchange] <;> linarith

/-- A linear functional invariant under the stabilizer of the first axis is
fixed, on traceless tests, by a single diagonal entry. -/
theorem axis_evaluation (L : Tensor → ℝ) (hadd : ∀ A B, L (A + B) = L A + L B)
    (hsmul : ∀ (c : ℝ) (A : Tensor), L (c • A) = c * L A)
    (hinv : ∀ Q : Tensor, Q.transpose * Q = 1 → Q *ᵥ axis = axis →
      ∀ A, L (transform Q A) = L A)
    (A : Tensor) (hA : A.trace = 0) :
    L A = L (diagonal ![2, -1, -1]) / 2 * A 0 0 := by
  have half (b c : ℝ) (hb : b * b = 1) (hc : c * c = 1) :
      L (transform (signs b c) A) = L A :=
    hinv _ (signs_orthogonal hb hc) (signs_axis b c) A
  have hs := congrArg L (signs_average A)
  rw [hadd, hadd, hadd, half (-1) 1 (by norm_num) (by norm_num),
    half 1 (-1) (by norm_num) (by norm_num), half (-1) (-1) (by norm_num) (by norm_num),
    hsmul] at hs
  have ht := congrArg L (interchange_average A hA)
  rw [hadd, hinv _ interchange_orthogonal interchange_axis, hsmul] at ht
  linarith only [hs, ht]

end StressTensor.TwoPoint
end
