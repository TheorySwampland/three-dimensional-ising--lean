module

public import IsingI.Marked.Definition
public import IsingI.Harnack.Graph

/-! An induced finite-domain model with a uniform field on a target set. -/

@[expose] public section
noncomputable section
namespace IsingI.BoxHit

open ConstructiveQFT.Model.Ising3D.ScalingLimit RandomCurrent

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The directed coupling matrix of the edge set induced by D. -/
def ordinaryCoupling (g : Graph V E) (D : Finset V) (u v : V) : ℝ :=
  ∑ e ∈ g.edges D, if v = g.right e then (if u = g.left e then g.coupling e else 0) else 0

/-- A field restricted to the target set. -/
def ordinaryField (t : ℝ) (W : Finset V) (v : V) : ℝ :=
  if v ∈ W then t else 0

end IsingI.BoxHit
end
