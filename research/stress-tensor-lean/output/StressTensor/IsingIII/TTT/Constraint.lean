module

public import StressTensor.IsingIII.TTT.Slope

/-! Two independent middle-slot divergence tests. All fractions use
the component tests with a half on each symmetric off-diagonal entry. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

variable {K : Kernel}

/-- The first test uses E₁₂, E₁₃ and the second transverse column. -/
theorem first_constraint (h : IsAdmissible K) :
    residual K (unitTest 0 1) (unitTest 0 2) 1 = beta K / 12 + 2 * gamma K / 3 := by
  rw [residual_formula h]
  simp only [unitTest, polar_tensor]
  norm_num [form, Polar.slopeX, Polar.slopeY, Polar.flip, Polar.dot, Polar.pair,
    Polar.sandwich, polar, Matrix.trace, Fin.sum_univ_three, single_apply]
  ring

/-- The second test uses E₁₁, E₂₃ and the same column. -/
theorem second_constraint (h : IsAdmissible K) :
    residual K (unitTest 0 0) (unitTest 1 2) 1 = alpha K / 9 - gamma K / 3 - delta K / 4 := by
  rw [residual_formula h]
  simp only [unitTest, polar_tensor]
  norm_num [form, Polar.slopeX, Polar.slopeY, Polar.flip, Polar.dot, Polar.pair,
    Polar.sandwich, polar, Matrix.trace, Fin.sum_univ_three, single_apply]
  ring

theorem beta_eq (h : IsAdmissible K) : beta K = -8 * gamma K := by
  have he := first_constraint h
  rw [residual_zero h] at he
  linarith only [he]

theorem delta_eq (h : IsAdmissible K) : delta K = 4 * (alpha K - 3 * gamma K) / 9 := by
  have he := second_constraint h
  rw [residual_zero h] at he
  linarith only [he]

theorem conserved_axial (h : IsAdmissible K) (A B C : Tensor) :
    axial K A B C =
      form (alpha K) (-8 * gamma K) (gamma K) (4 * (alpha K - 3 * gamma K) / 9)
        (polar A) (polar B) (polar C) := by
  rw [axial_formula h, beta_eq h, delta_eq h]

end StressTensor.IsingIII.TTT
end
