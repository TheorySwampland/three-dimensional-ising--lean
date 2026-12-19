module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick.Definition
public import StressTensor.IsingIII.TTT.Wick.Propagator
public import StressTensor.IsingIII.TTT.Wick.Pauli
public import StressTensor.IsingIII.TTT.BasisKernel.Basic

/-! The physical cycle definitions agree with the independent derivative
and Pauli conventions used in the diagonal computation. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick

theorem project_eq_st (A : Tensor) : project A = BasisKernel.st A := (tensor_polar A).symm

theorem differentiate_eq (w : List (Fin 3)) (f : Point 2 → ℝ) : differentiate w f = wordDiff w f := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [differentiate, ih]; rfl

theorem edge_eq (f : Point 2 → Point 2 → ℝ) (x y : Point 2) (l r : List (Fin 3)) :
    edge f x y l r = endpoint l r f x y := by
  simp only [edge, differentiate_eq, endpoint]

theorem scalarProp_eq : scalarProp = propagator [] := by
  funext x y
  exact (propagator_scalar x y).symm

theorem slash_eq (v : Point 2) : slash v = gamma v := rfl

end StressTensor.IsingIII.TTT.Wick
end
