module

public import StressTensor.IsingIII.DoubleCone.Basic

/-! The normalized Euclidean differential is inversion about the first
spatial unit vector followed by reflection of that spatial coordinate. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

def euclideanFrame (z : Point 2) : Tensor :=
  diagonal ![1, -1, 1] * inversionMatrix (z - ![0, 1, 0])

theorem euclideanFrame_apply (z : Point 2) (i j : Fin 3) :
    euclideanFrame z i j =
      (if i = 1 then -1 else 1) * inversionMatrix (z - ![0, 1, 0]) i j := by
  rw [euclideanFrame, diagonal_mul]
  fin_cases i <;> norm_num

end StressTensor.IsingIII.DoubleCone
end
