module

public import StressTensor.IsingIII.TTT.Wick.Transport.Basic

/-! Five symmetric trace-free tests and their nonzero entries in half units. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick

def basisTest : Fin 5 → Tensor := ![longitudinal, tiltX, tiltY, transverse, shear]

abbrev Entry := Index × Index × ℤ

/-- Each integer is twice the value of the indicated matrix entry. -/
def entries : Fin 5 → List Entry :=
  ![[(0,0,-1), (1,1,-1), (2,2,2)],
    [(0,2,2), (2,0,2)],
    [(1,2,2), (2,1,2)],
    [(0,0,2), (1,1,-2)],
    [(0,1,2), (1,0,2)]]

theorem project_basis (k : Fin 5) : project (basisTest k) = basisTest k := by
  have hs : (basisTest k).transpose = basisTest k := by
    ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl
  have ht : (basisTest k).trace = 0 := by
    fin_cases k <;> norm_num [basisTest, longitudinal, tiltX, tiltY, transverse, shear,
      Matrix.trace, Fin.sum_univ_three]
  rw [project, hs, ht, zero_div, zero_smul, sub_zero, ← two_smul ℝ, smul_smul]
  norm_num

theorem basis_fold (k : Fin 5) (f : Index → Index → ℝ) :
    (∑ i, ∑ j, project (basisTest k) i j * f i j) =
      ((entries k).map fun e => (e.2.2 : ℝ) / 2 * f e.1 e.2.1).sum := by
  rw [project_basis]
  fin_cases k <;>
    norm_num [entries, basisTest, longitudinal, tiltX, tiltY, transverse, shear,
      diagonal_apply, Fin.sum_univ_three]
  ring

end StressTensor.IsingIII.TTT.Wick
end
