module

public import StressTensor.IsingIII.DoubleCone.ComplexChart.Basic
public import StressTensor.IsingIII.DoubleCone.Euclidean.Identity

/-! Wick rotation conjugates the Euclidean frame on the two sides by
opposite phases. The complexified length scale is the positive Euclidean
length scale away from the pole. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.ComplexChart

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RealTime.Tube

theorem dC_wick (x : Point 2) : dC (wick x) = (euclideanDenom x : ℂ) := by
  rw [dC, euclideanDenom, euclidean_square]
  norm_num [wick, mul_pow, Complex.I_sq]
  ring

theorem scaleC_wick (x : Point 2) : scaleC (wick x) = (euclideanScale x : ℂ) := by
  simp [scaleC, dC_wick, euclideanScale]

theorem gC_wick (x : Point 2) : gC (wick x) = wick (h x) := by
  rw [gC, dC_wick, h, euclidean_square]
  funext i
  fin_cases i <;> norm_num [wick, mul_pow, Complex.I_sq] <;> ring

theorem wick_eq (x : Point 2) : wick x = wickFrame.mulVec (realPoint x) := by
  funext i
  fin_cases i <;> norm_num [wick, wickFrame, realPoint, mulVec_diagonal]

/-- In the time component the output gains i and the input gains -i. -/
theorem LC_wick (x : Point 2) :
    LC (wick x) = wickFrame * realMatrix (euclideanFrame x) * wickFrameInv := by
  ext i j : 1
  simp only [LC, Matrix.of_apply, dC_wick, wickFrame, wickFrameInv, mul_diagonal, diagonal_mul,
    realMatrix, euclideanFrame_apply, inversionMatrix, vecMulVec_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  rw [show radius (x - ![0, 1, 0]) ^ 2 = euclideanDenom x from (euclideanDenom_eq x).symm]
  fin_cases i <;> fin_cases j <;> norm_num [wick] <;> ring_nf
  simp [Complex.I_sq]

theorem LC_wick_apply (x : Point 2) (v : PointC) :
    (LC (wick x)).mulVec (wickFrame.mulVec v) =
      wickFrame.mulVec ((realMatrix (euclideanFrame x)).mulVec v) := by
  rw [LC_wick, mulVec_mulVec, Matrix.mul_assoc, wickFrameInv_cancel, Matrix.mul_one, mulVec_mulVec]

theorem factorC_real (Δ : ℝ) {x : Point 2} (hd : 0 < d x) :
    factorC Δ (realPoint x) = ((scale x ^ (Δ - 3) : ℝ) : ℂ) := by
  have hs : 0 < scale x := div_pos zero_lt_two hd
  rw [factorC, scaleC_real, Complex.ofReal_cpow hs.le]
  push_cast
  rfl

theorem factorC_wick (Δ : ℝ) {x : Point 2} (hx : x ≠ ex) :
    factorC Δ (wick x) = ((euclideanScale x ^ (Δ - 3) : ℝ) : ℂ) := by
  rw [factorC, scaleC_wick, Complex.ofReal_cpow (euclideanScale_pos hx).le]
  push_cast
  rfl

end StressTensor.IsingIII.DoubleCone.ComplexChart
end
