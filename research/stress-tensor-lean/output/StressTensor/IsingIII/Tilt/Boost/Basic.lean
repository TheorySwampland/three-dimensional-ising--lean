module

public import StressTensor.IsingIII.Tilt.Basic
public import StressTensor.IsingIII.RealTime.Candidate.Basic
import StressTensor.IsingIII.RealTime.Lorentz.Generation
import StressTensor.IsingIII.RealTime.Continuation.Lorentz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FinCases

/-! The boost with a prescribed spatial direction extends to all complex
rapidities. The same two spatial rotations conjugate the real and complex
actions. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Tilt

open Matrix UniqueCFT UniqueCFT.GNS.Spectrum
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open RealTime.Candidate (liftMatrix act)

/-- Complex rapidity in the first coordinate plane. -/
def axisPath (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![Complex.cosh z, Complex.sinh z, 0;
     Complex.sinh z, Complex.cosh z, 0;
     0, 0, 1]

def path (v : Circle) (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  liftMatrix (SpatialRotation.matrix v⁻¹) * axisPath z * liftMatrix (SpatialRotation.matrix v)

theorem L_proper (v : Circle) (t : ℝ) : IsProperOrthochronous (L v t) := by
  have h := RealTime.Lorentz.rotation_boost v⁻¹ t
  refine ⟨RealTime.Lorentz.proper_mul h.1 (SpatialRotation.proper v).1, ?_⟩
  rw [L, Matrix.mul_apply]
  simpa [SpatialRotation.matrix, Fin.sum_univ_succ] using h.2

theorem axisPath_real (t : ℝ) :
    axisPath t = liftMatrix (Diamond.boostMatrix 0 t) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [axisPath, liftMatrix, Diamond.boostMatrix]

theorem path_real (v : Circle) (t : ℝ) :
    path v t = liftMatrix (L v t) := by
  rw [path, axisPath_real, L, RealTime.Continuation.liftMatrix_mul,
    RealTime.Continuation.liftMatrix_mul]

theorem path_zero (v : Circle) : path v 0 = 1 := by
  have h : Diamond.boostMatrix 0 0 = 1 := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Diamond.boostMatrix, Matrix.one_apply]
  rw [← Complex.ofReal_zero, path_real, L, h, Matrix.mul_one, SpatialRotation.inverse]
  apply Matrix.ext
  intro i j
  simp [liftMatrix, Matrix.one_apply, apply_ite Complex.ofReal]

theorem axisPath_diff (i j : Fin 3) : Differentiable ℂ (fun z => axisPath z i j) := by
  fin_cases i <;> fin_cases j <;> simp [axisPath]

theorem path_diff (v : Circle) (i j : Fin 3) : Differentiable ℂ (fun z => path v z i j) := by
  intro z
  let A := liftMatrix (SpatialRotation.matrix v⁻¹)
  let B := liftMatrix (SpatialRotation.matrix v)
  have h (k : Fin 3) : DifferentiableAt ℂ (fun w => (A * axisPath w) i k) z := by
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun l _ => (axisPath_diff l k z).const_mul _
  change DifferentiableAt ℂ (fun w => ∑ k, (A * axisPath w) i k * B k j) z
  exact DifferentiableAt.fun_sum fun k _ => (h k).mul_const _

end StressTensor.IsingIII.Tilt
end
