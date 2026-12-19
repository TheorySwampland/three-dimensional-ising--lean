module

public import StressTensor.IsingIII.Conservation.Contact.Torus
public import StressTensor.IsingIII.Conservation.Geometry
public import StressTensor.IsingIII.Conservation.Basic

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation.Lattice

variable {N : ℕ}

/-- A square in one layer with its centre specified. -/
def patch (a : Site N) (r : ℕ) : Set (Site N) :=
  {p | Near r a.1 p.1 ∧ Near r a.2 p.2}

/-- The unnormalised transfer of the classical cubic Ising model.
The scalar relating it to the product of the two exponentials is
retained so that path products give the actual Gibbs weights. -/
structure Slice (N : ℕ) [NeZero N] (β : ℝ) where
  T : (Op (Site N))ˣ
  entry : ∀ x y, T.val x y = (Real.exp (β * (energy x +
    ∑ i, spin (x i) * spin (y i))) : ℂ)
  coupling : β ≠ 0
  h : ℝ
  field : h ≠ 0
  scale : ∃ c : ℂ, c ≠ 0 ∧ T.val = c • U β h

variable [NeZero N] {β : ℝ}

/-- Advance an inserted matrix by one unit of time. -/
def Slice.push (L : Slice N β) (A : Op (Site N)) : Op (Site N) :=
  L.T.val * A * L.T.inv

end StressTensor.IsingIII.Conservation.Lattice
