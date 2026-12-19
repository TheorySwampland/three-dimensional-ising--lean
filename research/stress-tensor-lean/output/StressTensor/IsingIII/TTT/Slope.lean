module

public import StressTensor.IsingIII.TTT.Test
public import StressTensor.IsingIII.TTT.Classification

/-! First variations of all five components in the moving frame.
The midpoint velocities have twice the unit-sphere normalization. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

variable {K : Kernel}

def Polar.slopeX (A : Polar) : Polar :=
  ⟨4 * A.x, 2 * A.p - 3 * A.a, 2 * A.q, -2 * A.x, -2 * A.y⟩

def Polar.slopeY (A : Polar) : Polar :=
  ⟨4 * A.y, 2 * A.q, -2 * A.p - 3 * A.a, 2 * A.y, -2 * A.x⟩

theorem polar_velocity_x (A : Tensor) : polar (velocity 0 A) = (polar A).slopeX := by
  simp only [polar, Polar.slopeX]
  congr 1 <;>
    norm_num [velocity, generator, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, single_apply] <;>
    ring

theorem polar_velocity_y (A : Tensor) : polar (velocity 1 A) = (polar A).slopeY := by
  simp only [polar, Polar.slopeY]
  congr 1 <;>
    norm_num [velocity, generator, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, single_apply] <;>
    ring

/-- The two endpoint variations after cancellation of the middle-slot
variation against the radial term. The third test is in the inverted frame. -/
def residual (K : Kernel) (A C : Tensor) (b : Fin 3) : ℝ :=
  let D := transform (inversionMatrix pole) C
  (axial K (velocity 0 A) (unitTest 0 b) D - axial K A (unitTest 0 b) (velocity 0 D) +
    (axial K (velocity 1 A) (unitTest 1 b) D - axial K A (unitTest 1 b) (velocity 1 D))) / 2

theorem residual_zero (h : IsAdmissible K) (A C : Tensor) (b : Fin 3) :
    residual K A C b = 0 := by
  simp only [residual, test_conservation h, zero_div]

theorem residual_formula (h : IsAdmissible K) (A C : Tensor) (b : Fin 3) :
    residual K A C b =
      let F := form (alpha K) (beta K) (gamma K) (delta K)
      let U := polar A
      let V := (polar C).flip
      let B := polar (single 0 b 1)
      let D := polar (single 1 b 1)
      (F U.slopeX B V - F U B V.slopeX + (F U.slopeY D V - F U D V.slopeY)) / 2 := by
  simp only [residual, axial_formula h, polar_velocity_x, polar_velocity_y, polar_flip,
    unitTest, polar_tensor]

end StressTensor.IsingIII.TTT
end
