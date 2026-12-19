module

public import StressTensor.IsingIII.TTT.BasisKernel.Basic

/-! The two axial amplitudes are unrestricted by the divergence. In every
column the endpoint variations cancel, and the moving middle test supplies
the full radial contribution. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.BasisKernel

open Matrix
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

/-- The endpoint variations have zero sum for arbitrary axial data. -/
theorem balance (p q : ℝ) (A D : Tensor) (b : Fin 3) :
    evaluate p q (velocity 0 A) (single 0 b 1) D -
      evaluate p q A (single 0 b 1) (velocity 0 D) +
    (evaluate p q (velocity 1 A) (single 1 b 1) D -
      evaluate p q A (single 1 b 1) (velocity 1 D)) = 0 := by
  simp only [evaluate, polar_velocity_x, polar_velocity_y]
  generalize polar A = U
  generalize polar D = V
  fin_cases b <;>
    norm_num [form, Polar.slopeX, Polar.slopeY, Polar.dot, Polar.pair, Polar.sandwich,
      polar, Matrix.trace, Fin.sum_univ_three, single_apply] <;> ring

/-- The midpoint frame moves at twice the unit-sphere speed. Hence the
two middle variations recover twice the dimension-three radial term. -/
theorem evaluate_middle_sum (p q : ℝ) (A D : Tensor) (b : Fin 3) :
    evaluate p q A (velocity 0 (single 0 b 1)) D +
      evaluate p q A (velocity 1 (single 1 b 1)) D =
    6 * evaluate p q A (single 2 b 1) D := by
  simp only [evaluate, polar_velocity_x, polar_velocity_y]
  generalize polar A = U
  generalize polar D = V
  fin_cases b <;>
    norm_num [form, Polar.slopeX, Polar.slopeY, Polar.dot, Polar.pair, Polar.sandwich,
      polar, Matrix.trace, Fin.sum_univ_three, single_apply] <;> ring

end StressTensor.IsingIII.TTT.BasisKernel
end
