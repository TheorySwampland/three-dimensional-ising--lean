module

public import StressTensor.IsingIII.TTT.Wick.Axis.Basis
public import StressTensor.IsingIII.TTT.Wick.Axis.TargetBasic

/-! Exact conversion of the integer axial tables to the real reflected
pairing and the conserved three-stress expression. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick

private theorem polar_basisTest (i : Fin 5) :
    polar (basisTest i) =
      ⟨axisCoord i 0, axisCoord i 1, axisCoord i 2, axisCoord i 3, axisCoord i 4⟩ := by
  fin_cases i <;> norm_num [polar, basisTest, axisCoord, longitudinal, tiltX, tiltY, transverse,
    shear, Matrix.trace, Fin.sum_univ_three, diagonal_apply]

private theorem reflect_tensor (A : Polar) :
    transform (inversionMatrix pole) A.tensor = A.flip.tensor := by
  rw [pole_reflection]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [transform, diagonal_mul, mul_diagonal, Polar.tensor, Polar.flip]

private theorem gram :
    ∀ i j : Fin 5, target2 i j = 9 * axisCoord i 0 * axisCoord j 0 -
      12 * axisDot i j + 12 * axisBlock i j := by decide

/-- Multiplying by six clears the denominators of the reflected two-point tests. -/
theorem target2_eq (i j : Fin 5) :
    (target2 i j : ℝ) = 6 * contract (project (basisTest i))
      (transform (inversionMatrix pole) (project (basisTest j))) := by
  rw [gram, project_eq_st, project_eq_st, BasisKernel.st, BasisKernel.st,
    reflect_tensor, Polar.contract_tensor, polar_basisTest, polar_basisTest]
  simp only [axisDot, axisBlock, Polar.dot, Polar.pair, Polar.flip]
  push_cast
  ring

/-- The three-point normalization is exact whenever the mixed coefficient
is an integer. -/
theorem target3_eq (p q : ℤ) (h : 9 ∣ 4 * p - 6 * q) (i j k : Fin 5) :
    (target3 p q i j k : ℝ) = -32 * evaluate (-(p : ℝ) / 32) (-(q : ℝ) / 32)
      (basisTest i) (basisTest j) (basisTest k) := by
  simp only [target3, evaluate, polar_basisTest, form, axisDot, axisBlock, axisSandwich,
    Polar.dot, Polar.pair, Polar.sandwich, Int.cast_add, Int.cast_mul, Int.cast_sub,
    Int.cast_neg, Int.cast_div_charZero h, Int.cast_ofNat]
  ring

end StressTensor.IsingIII.TTT.Wick
end
