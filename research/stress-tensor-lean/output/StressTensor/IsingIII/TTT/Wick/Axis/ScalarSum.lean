module

public import StressTensor.IsingIII.TTT.Wick.Axis.Basis
public import StressTensor.IsingIII.TTT.Wick.Axis.TargetBasic

/-! Integer scalar cycles for the five tests, including both ordered
off-diagonal entries at every non-diagonal vertex. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick

/-- Twice the matrix entries and eight times the vertex coefficients. -/
def scalarSparse (i : Fin 5) (f : Word → Word → ℤ) : ℤ :=
  ((entries i).map fun e =>
    e.2.2 * (6 * f [e.1] [e.2.1] - (f [e.1, e.2.1] [] + f [] [e.1, e.2.1]))).sum

/-- The signed integer edge, with separate outgoing and incoming words. -/
def scalarLink (s : ℤ) (a b : Word) : ℤ :=
  (-1 : ℤ) ^ b.length * edgeJet s (a ++ b)

def scalarPairSum (i j : Fin 5) : ℤ :=
  scalarSparse i fun a a' => scalarSparse j fun b b' =>
    scalarLink (-1) a b' * scalarLink 1 b a'

def scalarTripleSum (i j k : Fin 5) : ℤ :=
  scalarSparse i fun a a' => scalarSparse j fun b b' => scalarSparse k fun c c' =>
    scalarLink (-1) a b' * scalarLink (-1) b c' * scalarLink 2 c a'

theorem scalarPairSum_eq : ∀ i j : Fin 5, scalarPairSum i j = 32768 * target2 i j := by
  decide +kernel

theorem scalarTripleSum_eq :
    ∀ i j k : Fin 5, scalarTripleSum i j k = -65536 * target3 675 126 i j k := by
  decide +kernel

end StressTensor.IsingIII.TTT.Wick
end
