module

public import StressTensor.IsingIII.TTT.Wick.Green

/-! Integer Wick sums for one free real scalar. Each improved stress
vertex is scaled by 16 and each propagator by 32. The contraction counts
and the extra axial factor are restored only after the single loop sum. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix

/-- The ordered pair of stress legs is outgoing then incoming. -/
def scalarOut (i m : Index) : Word := ![[i], [i,i], []] m

def scalarIn (i m : Index) : Word := ![[i], [], [i,i]] m

def scalarCoeff (a : Diag) (i m : Index) : ℤ := a i * ![6, -1, -1] m

/-- Differentiation at the arrival end of an edge reverses its sign
once for each incoming derivative. -/
def scalarEdge (s : ℤ) (i m j n : Index) : ℤ :=
  (-1 : ℤ) ^ (scalarIn j n).length * edgeJet s (scalarOut i m ++ scalarIn j n)

def sum3 (f : Index → ℤ) : ℤ := f 0 + f 1 + f 2

def scalarSum (a : Diag) (f : Index → Index → ℤ) : ℤ :=
  sum3 fun i => sum3 fun m => scalarCoeff a i m * f i m

theorem scalarSum_eq (a : Diag) (f : Index → Index → ℤ) :
    scalarSum a f = ∑ i, ∑ m, scalarCoeff a i m * f i m := by
  simp only [Fin.sum_univ_three, scalarSum, sum3]

def scalar2 (a b : Diag) : ℤ :=
  scalarSum a fun i m => scalarSum b fun j n =>
    scalarEdge (-1) i m j n * scalarEdge 1 j n i m

def scalar3 (a b c : Diag) : ℤ :=
  scalarSum a fun i m => scalarSum b fun j n => scalarSum c fun k l =>
    scalarEdge (-1) i m j n * scalarEdge (-1) j n k l * scalarEdge 2 k l i m

theorem scalar2_nn : scalar2 nTest nTest = 294912 := by decide +kernel

theorem scalar2_ww : scalar2 wTest wTest = 393216 := by decide +kernel

theorem scalar3_nnn : scalar3 nTest nTest nTest = -44236800 := by decide +kernel

theorem scalar3_wnw : scalar3 wTest nTest wTest = -8257536 := by decide +kernel

end StressTensor.IsingIII.TTT.Wick
end
