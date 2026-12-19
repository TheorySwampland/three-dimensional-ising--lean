module

public import StressTensor.IsingIII.TTT.Linear

/-! Transverse orthogonal actions on the reference tests. The last
rotation used below is rational, so no limiting or density argument
is required to identify the invariant coefficients. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

theorem transform_add (Q A B : Tensor) :
    transform Q (A + B) = transform Q A + transform Q B := by
  simp only [transform, Matrix.mul_add, Matrix.add_mul]

theorem transform_smul (Q : Tensor) (r : ℝ) (A : Tensor) :
    transform Q (r • A) = r • transform Q A := by
  simp only [transform, Matrix.mul_smul, Matrix.smul_mul]

def turn (c s : ℝ) : Tensor := !![c,-s,0; s,c,0; 0,0,1]

variable {K : Kernel} {c s : ℝ}

theorem axial_turn (h : IsAdmissible K) (hcs : c ^ 2 + s ^ 2 = 1) (A B C : Tensor) :
    axial K (transform (turn c s) A) (transform (turn c s) B) (transform (turn c s) C) =
      axial K A B C := by
  apply axial_stabilizer h
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [turn, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> nlinarith
  · funext i
    fin_cases i <;> norm_num [turn, pole, mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply]

theorem turn_longitudinal (hcs : c ^ 2 + s ^ 2 = 1) :
    transform (turn c s) longitudinal = longitudinal := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [turn, transform, longitudinal, vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_three,
      diagonal_apply] <;> nlinarith

theorem turn_transverse (c s : ℝ) :
    transform (turn c s) transverse = (c ^ 2 - s ^ 2) • transverse + (2 * c * s) • shear := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [turn, transform, transverse, shear, vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_three,
      diagonal_apply] <;> ring

theorem turn_shear (c s : ℝ) :
    transform (turn c s) shear = (-(2 * c * s)) • transverse + (c ^ 2 - s ^ 2) • shear := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [turn, transform, transverse, shear, Matrix.mul_apply, Fin.sum_univ_three,
      diagonal_apply] <;> ring

theorem turn_tiltX (c s : ℝ) : transform (turn c s) tiltX = c • tiltX + s • tiltY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [turn, transform, tiltX, tiltY, Matrix.mul_apply, Fin.sum_univ_three]

theorem turn_tiltY (c s : ℝ) : transform (turn c s) tiltY = (-s) • tiltX + c • tiltY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [turn, transform, tiltX, tiltY, Matrix.mul_apply, Fin.sum_univ_three]

def mirror : Tensor := diagonal ![1,-1,1]

theorem axial_mirror (h : IsAdmissible K) (A B C : Tensor) :
    axial K (transform mirror A) (transform mirror B) (transform mirror C) = axial K A B C := by
  apply axial_stabilizer h
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [mirror, diagonal_mul, diagonal_apply, Matrix.one_apply]
  · funext i
    fin_cases i <;> norm_num [mirror, pole, mulVec_diagonal, Pi.single_apply]

theorem mirror_basis :
    transform mirror longitudinal = longitudinal ∧
    transform mirror transverse = transverse ∧
    transform mirror shear = -shear ∧
    transform mirror tiltX = tiltX ∧
    transform mirror tiltY = -tiltY := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [mirror, transform, longitudinal, transverse, shear, tiltX, tiltY,
      mul_diagonal, diagonal_mul, diagonal_apply]

end StressTensor.IsingIII.TTT
end
