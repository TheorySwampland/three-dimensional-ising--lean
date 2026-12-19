module

public import StressTensor.IsingIII.TTT.Wick.Axis.Basis
public import StressTensor.IsingIII.TTT.Wick.Fermion

/-! Integer Pauli cycles on the nonzero entries of the five axial tests.
The first matrix index chooses the Pauli matrix. The second index gives
the derivative direction on the incoming or outgoing edge. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick


/-- Both placements of the derivative at each nonzero entry, after
absorbing the arrival sign into the edge. Each vertex has scale four. -/
def intSpinFold (i : Fin 5) (f : Entry → Bool → ℤ) : ℤ :=
  ((entries i).map fun e => e.2.2 * (f e true + f e false)).sum

def intSpinPair (i j : Fin 5) : ℤ :=
  intSpinFold i fun a m => intSpinFold j fun b n =>
    trace4 a.1 (fermionEdge (-1) a.2.1 m b.2.1 n)
      b.1 (fermionEdge 1 b.2.1 n a.2.1 m)

def intSpinLoop (s t u : ℤ) (i j k : Fin 5) : ℤ :=
  intSpinFold i fun a m => intSpinFold j fun b n => intSpinFold k fun c l =>
    trace6 a.1 (fermionEdge s a.2.1 m b.2.1 n)
      b.1 (fermionEdge t b.2.1 n c.2.1 l) c.1 (fermionEdge u c.2.1 l a.2.1 m)

/-- Reversal also exchanges the last two polarizations. -/
def intSpinTriple (i j k : Fin 5) : ℤ :=
  intSpinLoop (-1) (-1) 2 i j k + intSpinLoop (-2) 1 1 i k j

end StressTensor.IsingIII.TTT.Wick
end
