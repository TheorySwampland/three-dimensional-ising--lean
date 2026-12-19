module

public import StressTensor.IsingIII.TTT.Wick.Axis.SpinInteger
public import StressTensor.IsingIII.TTT.Wick.Axis.TargetBasic

/-! Exact tables for the two- and three-point spinor loops, including
all off-diagonal polarizations and both triangle orientations. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

theorem intSpinPair_table (i j : Fin 5) : intSpinPair i j = -8192 * target2 i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem row0 (j k : Fin 5) :
    intSpinTriple 0 j k = 16384 * target3 540 144 0 j k := by
  fin_cases j <;> fin_cases k <;> decide +kernel

private theorem row1 (j k : Fin 5) :
    intSpinTriple 1 j k = 16384 * target3 540 144 1 j k := by
  fin_cases j <;> fin_cases k <;> decide +kernel

private theorem row2 (j k : Fin 5) :
    intSpinTriple 2 j k = 16384 * target3 540 144 2 j k := by
  fin_cases j <;> fin_cases k <;> decide +kernel

private theorem row3 (j k : Fin 5) :
    intSpinTriple 3 j k = 16384 * target3 540 144 3 j k := by
  fin_cases j <;> fin_cases k <;> decide +kernel

private theorem row4 (j k : Fin 5) :
    intSpinTriple 4 j k = 16384 * target3 540 144 4 j k := by
  fin_cases j <;> fin_cases k <;> decide +kernel

/-- The 125 entries are verified by separate reductions at each triple
of basis indices, so the kernel never needs to normalize a large array. -/
theorem intSpinTriple_table (i j k : Fin 5) :
    intSpinTriple i j k = 16384 * target3 540 144 i j k := by
  fin_cases i
  · exact row0 j k
  · exact row1 j k
  · exact row2 j k
  · exact row3 j k
  · exact row4 j k

end StressTensor.IsingIII.TTT.Wick
end
