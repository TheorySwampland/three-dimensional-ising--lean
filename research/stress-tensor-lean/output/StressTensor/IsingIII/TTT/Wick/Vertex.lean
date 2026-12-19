module

public import StressTensor.IsingIII.TTT.Wick.Scalar

/-! The real diagonal stress vertex and its two-leg expansion. The two
cross terms of the second derivative contribute equally to mode zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

def scalarWeight (A : Tensor) (i m : Index) : ℝ :=
  A i i * ![1 - 2 * (1 / 8), -(1 / 8), -(1 / 8)] m

def scalarFold (A : Tensor) (f : Index → Index → ℝ) : ℝ :=
  ∑ i, ∑ m, scalarWeight A i m * f i m

theorem scalarWeight_test (a : Diag) (i m : Index) :
    scalarWeight (test a) i m = (scalarCoeff a i m : ℝ) / 16 := by
  fin_cases m <;> norm_num [scalarWeight, test, scalarCoeff] <;> ring

/-- Expand the improvement term by Leibniz at a fixed coordinate, with
the outgoing and incoming derivatives kept on their respective legs. -/
theorem scalar_improvement (A : Tensor) (i : Index) (F : Word → Word → ℝ) :
    (∑ m, scalarWeight A i m * F (scalarOut i m) (scalarIn i m)) =
      A i i * (F [i] [i] - (1 / 8) * (F [i,i] [] + 2 * F [i] [i] + F [] [i,i])) := by
  norm_num [Fin.sum_univ_three, scalarWeight, scalarOut, scalarIn]
  ring

theorem scalarFold_expansion (A : Tensor) (F : Word → Word → ℝ) :
    scalarFold A (fun i m => F (scalarOut i m) (scalarIn i m)) =
      ∑ i : Index, A i i * (F [i] [i] - (1 / 8) * (F [i,i] [] + 2 * F [i] [i] + F [] [i,i])) :=
  Finset.sum_congr rfl fun i _ => scalar_improvement A i F

end StressTensor.IsingIII.TTT.Wick
end
