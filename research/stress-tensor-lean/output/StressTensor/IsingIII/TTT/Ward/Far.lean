module

public import StressTensor.IsingIII.TTT.Direction

/-! The distant stress in a chart centered at the marked origin.
The inverse distance is allowed to vanish in the chart expression. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Ward

open Matrix QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

/-- A finite expression for the reading rescaled by the sixth power
of the distance to the spectator. -/
def far (K : Kernel) (t : ℝ) (u : Point 2) (A B : Tensor) : ℝ :=
  angular K (t • pole - Kelvin.inv u) (transform (inversionMatrix u) A) B B /
    ((4 * Real.pi) ^ 3 * (radius (t • u - pole) * radius u) ^ 3)


end StressTensor.IsingIII.TTT.Ward
end
