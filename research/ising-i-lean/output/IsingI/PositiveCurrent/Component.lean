module

public import IsingI.PositiveCurrent.Basic
public import IsingI.PositiveCurrent.Subset

/-! A connected component in the doubled interaction.
Expanding each occupied edge by its exponential minus the constant term
keeps parallel edges distinct, while summing all positive multiplicities. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

open Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

def edgeActivity (e : E) (σ : V → Bool) : ℝ :=
  Real.exp (2 * g.coupling e * DSS.sgn (σ (g.left e)) * DSS.sgn (σ (g.right e))) - 1

def connEdges (D : Finset V) : Finset (Finset E) :=
  (g.edges D).powerset.filter fun U => ∀ x ∈ D, g.cluster U x = D

def connMoment (f : V → ℝ) (h : ℝ) (n : ℕ) (D : Finset V) : ℝ :=
  ∑ U ∈ g.connEdges D, spinAvg fun σ =>
    (∏ e ∈ U, g.edgeActivity e σ) * Real.exp (2*h * fieldY D f σ) * fieldY D f σ ^ n

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
