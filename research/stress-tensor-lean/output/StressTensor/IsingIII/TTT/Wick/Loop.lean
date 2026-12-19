module

public import StressTensor.IsingIII.TTT.Wick.Line
public import StressTensor.IsingIII.TTT.Wick.Vertex
public import StressTensor.IsingIII.TTT.Wick.Pauli

/-! Single-cycle contractions of the diagonal improved scalar stress
and of the two-component fermion stress. All propagator derivatives here
are actual derivatives, before any choice of positions or edge units. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

/-- All derivatives and vertex weights for one two-edge contraction. -/
def scalarDouble (x y : Point 2) (A B : Tensor) : ℝ :=
  scalarFold A fun i m => scalarFold B fun j n =>
    scalarLine x y i m j n * scalarLine y x j n i m

/-- One cycle in the scalar triangle. The leg-label sum comes later. -/
def scalarTriangle (x y z : Point 2) (A B C : Tensor) : ℝ :=
  scalarFold A fun i m => scalarFold B fun j n => scalarFold C fun k l =>
    scalarLine x y i m j n * scalarLine y z j n k l * scalarLine z x k l i m

/-- For a diagonal test the spinor stress uses half the difference of the
two endpoint derivatives. The incoming sign is included in spinVector. -/
def spinWeight (A : Tensor) (i : Index) : ℝ := A i i / 2

theorem spinWeight_test (a : Diag) (i : Index) :
    spinWeight (test a) i = (a i : ℝ) / 4 := by
  rw [spinWeight, test, diagonal_apply_eq]
  ring

theorem spin_vertex (A : Tensor) (i : Index) (f : Bool → ℝ) :
    (∑ m : Bool, spinWeight A i * ((if m then 1 else -1) * f m)) =
      A i i / 2 * (f true - f false) := by
  simp [spinWeight]
  ring

def spinDouble (x y : Point 2) (i : Index) (m : Bool) (j : Index) (n : Bool) : ℝ :=
  (pauli i * gamma (spinVector x y i m j n) *
    pauli j * gamma (spinVector y x j n i m)).trace.re

def spinTriangle (x y z : Point 2)
    (i : Index) (m : Bool) (j : Index) (n : Bool) (k : Index) (l : Bool) : ℝ :=
  (pauli i * gamma (spinVector x y i m j n) *
    pauli j * gamma (spinVector y z j n k l) *
    pauli k * gamma (spinVector z x k l i m)).trace.re

/-- The two-vertex trace before the sign and Majorana factor. -/
def diracDouble (x y : Point 2) (A B : Tensor) : ℝ :=
  ∑ i : Index, ∑ m : Bool, ∑ j : Index, ∑ n : Bool,
    spinWeight A i * spinWeight B j * spinDouble x y i m j n

/-- One orientation of the three-vertex trace. -/
def diracTriangle (x y z : Point 2) (A B C : Tensor) : ℝ :=
  ∑ i : Index, ∑ m : Bool, ∑ j : Index, ∑ n : Bool, ∑ k : Index, ∑ l : Bool,
    spinWeight A i * spinWeight B j * spinWeight C k * spinTriangle x y z i m j n k l

end StressTensor.IsingIII.TTT.Wick
end
