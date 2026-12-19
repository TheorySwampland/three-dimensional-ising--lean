module

public import StressTensor.IsingIII.TTT.Wick.Scalar.Matrix
public import StressTensor.IsingIII.TTT.Wick.Trace

/-! The real cycles are traces of alternating stress and propagator
matrices. This representation pairs both transformations at each vertex
before any scalar length factor is canceled. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Scalar

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick
open UniqueCFT

theorem pair_trace (x y : Point 2) (A B : Tensor) :
    scalarPair x y A B =
      2 * (stress A * propagatorMatrix x y * stress B * propagatorMatrix y x).trace := by
  rw [scalarPair]
  congr 1
  simp only [vertex_word, vertex_expand, Matrix.mul_assoc, Matrix.trace,
    diag_apply, Matrix.mul_apply, propagatorMatrix, of_apply, line, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem triple_trace (x y z : Point 2) (A B C : Tensor) :
    scalarTriple x y z A B C =
      8 * (stress A * propagatorMatrix x y * stress B * propagatorMatrix y z *
        stress C * propagatorMatrix z x).trace := by
  rw [scalarTriple]
  congr 1
  simp only [vertex_word, vertex_expand, Matrix.mul_assoc, Matrix.trace,
    diag_apply, Matrix.mul_apply, propagatorMatrix, of_apply, line, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  ring

end StressTensor.IsingIII.TTT.Wick.Scalar
end
