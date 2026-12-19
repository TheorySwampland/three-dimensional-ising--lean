module

public import StressTensor.IsingIII.TTT.Constraint
public import StressTensor.IsingIII.TTT.Sphere

/-! The finite-chart form of the unit-sphere divergence. The two
coordinate curves have unit tangent vectors at the pole. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

variable {K : Kernel}

/-- The inverted-frame trilinear form G, realized using finite points. -/
def angular (K : Kernel) (n : Point 2) (A B C : Tensor) : ℝ :=
  pair K n ((2 : ℝ) • n) A B C

/-- Sum of the two tangential derivatives minus the radial derivative
contribution for an insertion of dimension three. -/
def angularDivergence (K : Kernel) (A C : Tensor) (b : Fin 3) : ℝ :=
  deriv (fun t => angular K (spherePath 0 t) A (unitTest 0 b) C) 0 +
  deriv (fun t => angular K (spherePath 1 t) A (unitTest 1 b) C) 0 -
  3 * angular K pole A (unitTest 2 b) C

theorem angular_divergence_eq (h : IsAdmissible K) (A C : Tensor) (b : Fin 3) :
    angularDivergence K A C b = residual K A C b := by
  have hm := congrArg (fun B => axial K A B (transform (inversionMatrix pole) C)) (test_velocity b)
  rw [axial_add₂ h, axial_smul₂ h] at hm
  unfold angularDivergence angular residual
  rw [angular_derivative h (by decide : (0 : Fin 3) ≠ 2),
    angular_derivative h (by decide : (1 : Fin 3) ≠ 2), axis_pair h]
  dsimp only
  linarith only [hm]

theorem angular_conservation (h : IsAdmissible K) (A C : Tensor) (b : Fin 3) :
    angularDivergence K A C b = 0 := by
  rw [angular_divergence_eq h, residual_zero h]

theorem angular_components (h : IsAdmissible K) :
    angularDivergence K (unitTest 0 1) (unitTest 0 2) 1 = beta K / 12 + 2 * gamma K / 3 ∧
    angularDivergence K (unitTest 0 0) (unitTest 1 2) 1 =
      alpha K / 9 - gamma K / 3 - delta K / 4 :=
  ⟨(angular_divergence_eq h _ _ _).trans (first_constraint h),
    (angular_divergence_eq h _ _ _).trans (second_constraint h)⟩

end StressTensor.IsingIII.TTT
end
