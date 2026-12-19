module

public import StressTensor.IsingIII.TTT.Conservation

/-! The symmetric trace-free component tests and the middle-slot
contribution to the moving-frame divergence. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

variable {K : Kernel}

/-- The test Eᵢⱼ. Coordinates 0 and 1 are transverse and 2 is longitudinal. -/
def unitTest (i j : Fin 3) : Tensor := (polar (single i j 1)).tensor

theorem unitTest_eq (i j : Fin 3) :
    unitTest i j = (1 / 2 : ℝ) • (single i j 1 + single j i 1 : Tensor) -
      (if i = j then (1 / 3 : ℝ) else 0) • (1 : Tensor) := by
  rw [unitTest, tensor_polar, transpose_single]
  congr 2
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.trace, Fin.sum_univ_three, single_apply]

theorem axial_test (h : IsAdmissible K) (A C : Tensor) (d b : Fin 3) :
    axial K A (unitTest d b) C = axial K A (single d b 1) C := by
  rw [unitTest, axial_swap₁₂ h, axial_project₁ h, axial_swap₁₂ h]

/-- The two transverse changes of the middle test give twice the
dimension-three radial term, since the midpoint frame moves twice as fast. -/
theorem test_velocity (b : Fin 3) :
    velocity 0 (unitTest 0 b) + velocity 1 (unitTest 1 b) = (6 : ℝ) • unitTest 2 b := by
  ext i j
  simp only [velocity, generator, unitTest_eq, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, transpose_apply, smul_eq_mul]
  fin_cases b <;> fin_cases i <;> fin_cases j <;> norm_num [single_apply, Matrix.one_apply]

theorem test_conservation (h : IsAdmissible K) (A C : Tensor) (b : Fin 3) :
    axial K (velocity 0 A) (unitTest 0 b) C - axial K A (unitTest 0 b) (velocity 0 C) +
    (axial K (velocity 1 A) (unitTest 1 b) C - axial K A (unitTest 1 b) (velocity 1 C)) = 0 := by
  simp only [axial_test h]
  exact axial_conservation h A C b

end StressTensor.IsingIII.TTT
end
