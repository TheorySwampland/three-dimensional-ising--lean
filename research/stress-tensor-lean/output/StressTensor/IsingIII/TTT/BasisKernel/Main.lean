module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Definition
import StressTensor.IsingIII.TTT.BasisKernel.Realization

/-! The two real parameters are independent even when all the conformal
and conservation conditions are imposed. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Basis

open QFTInfra.Foundation

/-- Every pair of axial readings is realized by the edge-reflection
kernel, uniquely up to the values on coincidence diagonals. -/
theorem exists_unique_separated_kernel (p q : ℝ) :
    ∃ K : Kernel, IsAdmissible K ∧
      axial K longitudinal longitudinal longitudinal = p ∧
      axial K transverse longitudinal transverse = q ∧
      ∀ L : Kernel, IsAdmissible L →
        axial L longitudinal longitudinal longitudinal = p →
        axial L transverse longitudinal transverse = q →
        ∀ x : Config 2 3, Function.Injective x → ∀ A : Fin 3 → Tensor, L x A = K x A :=
  StressTensor.IsingIII.TTT.BasisKernel.realization p q

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Basis
