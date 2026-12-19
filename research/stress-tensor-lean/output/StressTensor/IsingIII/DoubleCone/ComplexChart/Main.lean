module

public import StressTensor.IsingIII.DoubleCone.ComplexChart.Wick
public import StressTensor.IsingIII.DoubleCone.ComplexChart.Derivative

/-! The scaled differential on both slices and the phase of each lower
time index. The two phases of a transported matrix can be moved onto the
original pair before contraction with a vector-valued kernel. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.ComplexChart

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RealTime.Tube

theorem realMatrix_mulVec (A : Tensor) (v : Point 2) :
    (realMatrix A).mulVec (realPoint v) = realPoint (A.mulVec v) := by
  funext i
  simp [realMatrix, realPoint, mulVec, dotProduct]

theorem realPoint_smul (c : ℝ) (v : Point 2) :
    realPoint (c • v) = (c : ℂ) • realPoint v := by
  funext i
  simp [realPoint]

/-- Restriction to real points preserves the full differential. -/
theorem fderiv_gC_real {x : Point 2} (hd : d x ≠ 0) (v : Point 2) :
    fderiv ℂ gC (realPoint x) (realPoint v) = realPoint (scale x • (L x).mulVec v) := by
  have hn : dC (realPoint x) ≠ 0 := by rw [dC_real]; exact Complex.ofReal_ne_zero.mpr hd
  rw [fderiv_gC_apply hn, scaleC_real, LC_real, realMatrix_mulVec, realPoint_smul]

/-- The Euclidean velocity receives the same Wick phase as the input.
There is no further sign and the scale is the Euclidean one. -/
theorem fderiv_gC_wick {x : Point 2} (hx : x ≠ ex) (v : Point 2) :
    fderiv ℂ gC (wick x) (wick v) =
      wick (euclideanScale x • (euclideanFrame x).mulVec v) := by
  have hn : dC (wick x) ≠ 0 := by
    rw [dC_wick]
    exact Complex.ofReal_ne_zero.mpr (euclideanDenom_pos hx).ne'
  rw [fderiv_gC_apply hn, scaleC_wick, wick_eq v, LC_wick_apply, realMatrix_mulVec, wick_eq,
    realPoint_smul, mulVec_smul]

/-- Every lower time index contributes -i on the Wick slice. -/
def lowerPhase (i j : Fin 3) : ℂ :=
  (-Complex.I) ^ ((if i = 0 then 1 else 0) + (if j = 0 then 1 else 0) : ℕ)

def lower (A : TensorC) : TensorC := wickFrameInv * A * wickFrameInv.transpose

private theorem lowerPhase_eq (i j : Fin 3) :
    lowerPhase i j = (![-Complex.I, 1, 1] : PointC) i * (![-Complex.I, 1, 1] : PointC) j := by
  fin_cases i <;> fin_cases j <;> norm_num [lowerPhase, pow_two]

theorem lower_apply (A : TensorC) (i j : Fin 3) :
    lower A i j = lowerPhase i j * A i j := by
  rw [lower, wickFrameInv, diagonal_transpose, mul_diagonal, diagonal_mul, lowerPhase_eq]
  ring

theorem lower_frame (x : Point 2) :
    wickFrameInv * LC (wick x) = realMatrix (euclideanFrame x) * wickFrameInv := by
  rw [LC_wick, ← Matrix.mul_assoc, ← Matrix.mul_assoc, wickFrameInv_cancel, Matrix.one_mul]

theorem lower_transform (x : Point 2) (A : TensorC) :
    lower (LC (wick x) * A * (LC (wick x)).transpose) =
      realMatrix (euclideanFrame x) * lower A * (realMatrix (euclideanFrame x)).transpose := by
  have ht := congrArg Matrix.transpose (lower_frame x)
  rw [transpose_mul, transpose_mul] at ht
  unfold lower
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, lower_frame]
  simp only [Matrix.mul_assoc, ht]

private theorem lower_frame_apply (x : Point 2) (i a : Fin 3) :
    (![-Complex.I, 1, 1] : PointC) i * LC (wick x) i a =
      (euclideanFrame x i a : ℂ) * (![-Complex.I, 1, 1] : PointC) a := by
  have he := congrArg (fun M : TensorC => M i a) (lower_frame x)
  simpa only [wickFrameInv, diagonal_mul, mul_diagonal, realMatrix, Matrix.of_apply] using he

theorem phase_component (x : Point 2) (i j a b : Fin 3) :
    LC (wick x) i a * LC (wick x) j b * lowerPhase i j =
      lowerPhase a b * ((transform (euclideanFrame x) (single a b 1) i j : ℝ) : ℂ) := by
  have ht : transform (euclideanFrame x) (single a b 1) i j =
      euclideanFrame x i a * euclideanFrame x j b := by
    rw [transform, single_eq_single_vecMulVec_single, mul_vecMulVec, vecMulVec_mul,
      vecMul_transpose, mulVec_single_one, mulVec_single_one, vecMulVec_apply]
    rfl
  rw [ht, Complex.ofReal_mul, lowerPhase_eq, lowerPhase_eq]
  have h₁ := lower_frame_apply x i a
  have h₂ := lower_frame_apply x j b
  refine Eq.trans ?_ ((congrArg₂ (· * ·) h₁ h₂).trans ?_) <;> ring

/-- The component identity contracts against arbitrary complex vectors,
so no choice of test vector is needed to move the Wick phases. -/
theorem phase_sum {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (x : Point 2) (a b : Fin 3) (H : Fin 3 → Fin 3 → V) :
    (∑ i, ∑ j, (LC (wick x) i a * LC (wick x) j b) • (lowerPhase i j • H i j)) =
      lowerPhase a b • ∑ i, ∑ j, ((transform (euclideanFrame x) (single a b 1) i j : ℝ) : ℂ) •
        H i j := by
  simp only [smul_smul, phase_component, Finset.smul_sum]

#check @realMatrix_mulVec
#print axioms realMatrix_mulVec
#check @realPoint_smul
#print axioms realPoint_smul
#check @fderiv_gC_real
#print axioms fderiv_gC_real
#check @fderiv_gC_wick
#print axioms fderiv_gC_wick
#check @lower_apply
#print axioms lower_apply
#check @lower_frame
#print axioms lower_frame
#check @lower_transform
#print axioms lower_transform
#check @phase_component
#print axioms phase_component
#check @phase_sum
#print axioms phase_sum

end StressTensor.IsingIII.DoubleCone.ComplexChart
end
