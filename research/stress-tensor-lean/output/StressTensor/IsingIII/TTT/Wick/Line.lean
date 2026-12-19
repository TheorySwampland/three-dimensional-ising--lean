module

public import StressTensor.IsingIII.TTT.Wick.Propagator
public import StressTensor.IsingIII.TTT.Wick.Scalar
public import StressTensor.IsingIII.TTT.Wick.Fermion

/-! Two differentiated propagators with independent endpoints. The
fermion line is recorded in Clifford vector components. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open QFTInfra.Foundation

/-- The scalar line with the two words prescribed by its endpoint modes. -/
def scalarLine (x y : Point 2) (i m j n : Index) : ℝ :=
  endpoint (scalarOut i m) (scalarIn j n) (propagator []) x y

/-- The extra sign belongs to the incoming derivative at the second vertex. -/
def spinVector (x y : Point 2) (i : Index) (m : Bool) (j : Index) (n : Bool) : Point 2 :=
  fun r => (if n then 1 else -1) *
    endpoint (fermionOut i m) (fermionIn j n) (fun a b => -propagator [r] a b) x y

end StressTensor.IsingIII.TTT.Wick
end
