module

public import StressTensor.IsingIII.TTT.Wick.Spin.CycleVertex

/-! Block traces for the Majorana pair and the oriented triangle.
The loop sign and the Majorana normalization apply to the closed readings. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Spin

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick

theorem pair_trace (x y : Point 2) (A B : Tensor) :
    majoranaPair x y A B = -(1 / 2) * readTrace (vertex A * line x y * vertex B * line y x) := by
  unfold majoranaPair
  congr 1
  symm
  simp only [Matrix.mul_assoc]
  apply vertex_read
  intro U a b
  apply vertex_insert
  intro V c d
  simp only [Matrix.mul_assoc]
  rfl

theorem oriented_trace (x y z : Point 2) (A B C : Tensor) :
    orientedTriple x y z A B C =
      readTrace (vertex A * line x y * vertex B * line y z * vertex C * line z x) := by
  unfold orientedTriple
  symm
  simp only [Matrix.mul_assoc]
  apply vertex_read
  intro U a b
  apply vertex_insert
  intro V c d
  apply vertex_insert
  intro W e f
  simp only [Matrix.mul_assoc]
  rfl

end StressTensor.IsingIII.TTT.Wick.Spin
end
