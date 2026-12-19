module

public import StressTensor.IsingIII.TTT.Wick.Reading
public import StressTensor.IsingIII.TTT.BasisKernel.Column

/-! Unit matching on the measured polarizations. The Wick identities
are first derived from actual endpoint derivatives. Only then are the
three-point readings compared with the two basis kernels. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

open BasisKernel (scalarKernel majoranaKernel readings)

/-- The two-point unit shared by one real scalar and one Majorana field. -/
def twoPointUnit : ℝ := 3 / (2 * (4 * Real.pi) ^ 2)

theorem axial_norm :
    contract longitudinal (transform (inversionMatrix pole) longitudinal) = 3 / 2 ∧
    contract transverse (transform (inversionMatrix pole) transverse) = 2 := by
  rw [pole_reflection]
  norm_num [transform, contract, longitudinal, transverse, Fin.sum_univ_three,
    diagonal_apply, diagonal_mul, mul_diagonal]

/-- Restore the two-point units on both diagonal tests. -/
theorem two_point_unit (A : Tensor) (h : A = longitudinal ∨ A = transverse) :
    scalarTT 0 pole A A = twoPointUnit * contract A (transform (inversionMatrix pole) A) ∧
    majoranaTT 0 pole A A = twoPointUnit * contract A (transform (inversionMatrix pole) A) := by
  have hp := Real.pi_pos
  have hn : (4 * Real.pi) ^ 2 ≠ 0 := by positivity
  rcases h with rfl | rfl
  · rw [axial_norm.1, twoPointUnit]
    constructor <;> apply mul_left_cancel₀ hn
    · rw [scalar_two.1]
      field_simp
      norm_num
    · rw [majorana_two.1]
      field_simp
      norm_num
  · rw [axial_norm.2, twoPointUnit]
    constructor <;> apply mul_left_cancel₀ hn
    · rw [scalar_two.2]
      field_simp
    · rw [majorana_two.2]
      field_simp

/-- Equality of the actual Wick contractions and the two explicit
structure kernels on precisely the two axial polarizations. -/
theorem three_point_unit (A : Tensor) (h : A = longitudinal ∨ A = transverse) :
    scalarTTT (-pole) 0 pole A longitudinal A =
      scalarKernel ![-pole, 0, pole] ![A, longitudinal, A] ∧
    majoranaTTT (-pole) 0 pole A longitudinal A =
      majoranaKernel ![-pole, 0, pole] ![A, longitudinal, A] := by
  have hn : 8 * (4 * Real.pi) ^ 3 ≠ 0 := by positivity
  rcases h with rfl | rfl
  · exact ⟨mul_left_cancel₀ hn (scalar_three.1.trans (readings (-675 / 32) (-126 / 32)).1.symm),
      mul_left_cancel₀ hn (majorana_three.1.trans (readings (-540 / 32) (-144 / 32)).1.symm)⟩
  · exact ⟨mul_left_cancel₀ hn (scalar_three.2.trans (readings (-675 / 32) (-126 / 32)).2.symm),
      mul_left_cancel₀ hn (majorana_three.2.trans (readings (-540 / 32) (-144 / 32)).2.symm)⟩

end StressTensor.IsingIII.TTT.Wick
end
