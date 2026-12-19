module

public import StressTensor.IsingIII.TTT.Wick.Loop
public import StressTensor.IsingIII.TTT.Wick.Label
public import StressTensor.IsingIII.TTT.Wick.Pairing

/-! Normal-ordered scalar pairings. The two legs are distinguished in
each matching, and are summed with the symmetric improved vertex. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

/-- Derivative word on a fixed labelled leg, before orienting the edge. -/
def leg (i m : Index) (b : Bool) : Word := if b then scalarIn i m else scalarOut i m

/-- Orient a two-point pairing using the leg labelled false at vertex zero. -/
def Pairing.start (P : Pairing 2) : Bool := !(pairEquiv P)

theorem Pairing.double_edges (P : Pairing 2) :
    P.partner (0, false) = (1, !P.start) ∧ P.partner (1, P.start) = (0, true) := by
  rw [P.from_zero, P.from_one]
  simp [Pairing.start, show pairEquiv P = (P.partner (0, false)).2 from rfl]

theorem oriented_line (x y : Point 2) (i m j n : Index) (b c : Bool) :
    scalarLine x y i (orient b m) j (orient c n) =
      endpoint (leg i m b) (leg j n (!c)) (propagator []) x y := by
  rw [scalarLine, scalarOut_orient, scalarIn_orient]
  cases c <;> rfl

/-- Pairing-dependent label change at one vertex. -/
def labelledFold (A : Tensor) (b : Bool) (f : Index → Index → ℝ) : ℝ :=
  scalarFold A (fun i m => f i (orient b m))

theorem labelledFold_eq (A : Tensor) (b : Bool) (f : Index → Index → ℝ) :
    labelledFold A b f = scalarFold A f := scalarFold_orient A b f

/-- Normal-ordered two-point function in the real-scalar normalization. -/
def scalarTT (x y : Point 2) (A B : Tensor) : ℝ :=
  ∑ P : Pairing 2,
    labelledFold A false fun i m => labelledFold B P.start fun j n =>
      scalarLine x y i m j n * scalarLine y x j n i m

/-- The three out-legs used in the cycle are determined by the matching.
By `Pairing.forward` their mates are precisely the next incoming legs. -/
def scalarTTT (x y z : Point 2) (A B C : Tensor) : ℝ :=
  ∑ P : Pairing 3,
    labelledFold A (P.out 0) fun i m => labelledFold B (P.out 1) fun j n =>
      labelledFold C (P.out 2) fun k l =>
        scalarLine x y i m j n * scalarLine y z j n k l * scalarLine z x k l i m

theorem scalarTT_eq (x y : Point 2) (A B : Tensor) :
    scalarTT x y A B = 2 * scalarDouble x y A B := by
  simp only [scalarTT, labelledFold_eq, scalarDouble, Finset.sum_const, Finset.card_univ,
    card_two, nsmul_eq_mul]
  norm_num

theorem scalarTTT_eq (x y z : Point 2) (A B C : Tensor) :
    scalarTTT x y z A B C = 8 * scalarTriangle x y z A B C := by
  simp only [scalarTTT, labelledFold_eq, scalarTriangle, Finset.sum_const, Finset.card_univ,
    card_three, nsmul_eq_mul]
  norm_num

end StressTensor.IsingIII.TTT.Wick
end
