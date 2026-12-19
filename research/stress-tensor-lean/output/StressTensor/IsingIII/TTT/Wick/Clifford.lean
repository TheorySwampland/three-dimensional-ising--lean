module

public import StressTensor.IsingIII.TTT.Wick.Green

/-! Integer formulas for the two-component Clifford traces. Pairing
with the first generator gives alternating signs and each residual
four-generator trace consists of three scalar products of pairs. -/

@[expose] public section
namespace StressTensor.IsingIII.TTT.Wick

def intDot (v w : Diag) : ℤ := v 0 * w 0 + v 1 * w 1 + v 2 * w 2

/-- Trace of four generators in order i, v, j, w. -/
def trace4 (i : Index) (v : Diag) (j : Index) (w : Diag) : ℤ :=
  2 * (v i * w j - kr i j * intDot v w + w i * v j)

/-- Trace of six generators in order i, v, j, w, k, z. The factor two
is the trace of the identity in the Pauli representation. -/
def trace6 (i : Index) (v : Diag) (j : Index) (w : Diag) (k : Index) (z : Diag) : ℤ :=
  2 * (v i * (w j * z k - kr j k * intDot w z + z j * w k) -
    kr i j * (intDot v w * z k - v k * intDot w z + intDot v z * w k) +
    w i * (v j * z k - v k * z j + intDot v z * kr j k) -
    kr i k * (v j * intDot w z - intDot v w * z j + intDot v z * w j) +
    z i * (v j * w k - intDot v w * kr j k + v k * w j))

end StressTensor.IsingIII.TTT.Wick
