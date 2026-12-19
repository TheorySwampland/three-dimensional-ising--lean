module

public import StressTensor.IsingIII.TTT.Direction

/-! The nine projected matrix units resolve the identity on the space of
symmetric trace-free polarizations, also in a rotated frame. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Ward

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

/-- The trace of the symmetric trace-free projector in three dimensions. -/
theorem trace_norm : (∑ i : Fin 3, ∑ j : Fin 3, contract (unitTest i j) (unitTest i j)) = 5 := by
  simp only [unitTest, Polar.contract_tensor, polar, Matrix.trace, diag_apply, Fin.sum_univ_three]
  norm_num [Polar.dot, Polar.pair, single_apply]

private theorem contract_test (P : Polar) (i j : Fin 3) :
    contract P.tensor (unitTest i j) = P.tensor i j := by
  rw [unitTest, Polar.contract_tensor]
  fin_cases i <;> fin_cases j <;>
    norm_num [polar, Polar.dot, Polar.pair, Polar.tensor, Matrix.trace, Fin.sum_univ_three,
      single_apply] <;> ring

/-- The transformed matrix units give the same sum of squares for every
linear reading on the five-dimensional space. -/
theorem projected_trace {Q : Tensor} (hQ : Q.transpose * Q = 1) (P : Polar) :
    (∑ i : Fin 3, ∑ j : Fin 3,
      (contract P.tensor (transform Q.transpose (unitTest i j))) ^ 2) =
      contract P.tensor P.tensor := by
  have hp := tensor_polar_of_symm (transform_symm Q P.symmetric)
    ((transform_trace hQ _).trans P.traceless)
  have he (i j : Fin 3) : contract P.tensor (transform Q.transpose (unitTest i j)) =
      transform Q P.tensor i j := by
    rw [← contract_transform hQ, transform_comp, mul_eq_one_symm hQ, transform_id]
    conv => lhs; rw [← hp, contract_test, hp]
  simp only [he, sq]
  exact contract_transform hQ P.tensor P.tensor

end StressTensor.IsingIII.TTT.Ward
end
