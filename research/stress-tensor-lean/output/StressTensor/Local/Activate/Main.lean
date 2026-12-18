module

public import StressTensor.Local.Activate.Column
import StressTensor.Affine.Norm.Main

/-! Uniform fourth-power decay of the true precision column in the
exterior pairing, with no additional assumptions on the response. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Activate

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

theorem exists_column (ν : CriticalState) (A : Tensor) : ColumnBound ν A :=
  of_score ν A (Affine.Norm.global_bound ν (by norm_num))

end StressTensor.Local.Activate
end
