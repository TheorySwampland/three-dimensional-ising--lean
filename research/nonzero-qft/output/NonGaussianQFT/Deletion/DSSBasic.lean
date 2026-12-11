module

public import NonGaussianQFT.Current.Basic

/-! The zero-field second variation of the spin covariance in any signed field. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Infinitesimal form of the Ding–Song–Sun covariance inequality.
The quadratic form in the last two legs of the fourth cumulant is
nonpositive for each fixed pair of sites, with no sign restriction on `a`. -/
def SignedFourth (g : Graph V E) : Prop :=
  ∀ (D : Finset V) (i j : V) (a : V → ℝ),
    (∑ x, ∑ y, a x * a y * (g.Z D (pair i j + pair x y) / g.Z D 0 -
      g.corr D i j * g.corr D x y)) ≤
      2 * (∑ x, a x * g.corr D i x) * (∑ x, a x * g.corr D j x)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
