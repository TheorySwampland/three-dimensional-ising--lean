module

public import StressTensor.IsingIII.TTT.Wick.Axis.SpinTable
public import StressTensor.IsingIII.TTT.Wick.Axis.SpinLoop

/-! The complete normalized Majorana pair and triple readings on
the five symmetric trace-free tests. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick

/-- The Majorana two-point function on the full polarization basis. -/
theorem majoranaPair_basis (i j : Fin 5) :
    (4 * Real.pi) ^ 2 * majoranaPair 0 pole (basisTest i) (basisTest j) =
      (target2 i j : ℝ) / 4 := by
  rw [spinPair_sum, intSpinPair_table, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
  have hπ := Real.pi_pos
  field_simp
  ring

/-- The Majorana triangle with both cyclic orientations and the axial
factor eight, on every triple of basis polarizations. -/
theorem majoranaTriple_basis (i j k : Fin 5) :
    8 * (4 * Real.pi) ^ 3 * majoranaTriple (-pole) 0 pole (basisTest i) (basisTest j) (basisTest k) =
      -(target3 540 144 i j k : ℝ) / 32 := by
  rw [spinTriple_sum, intSpinTriple_table, Int.cast_mul, Int.cast_ofNat]
  have hπ := Real.pi_pos
  field_simp
  ring

end StressTensor.IsingIII.TTT.Wick
end
