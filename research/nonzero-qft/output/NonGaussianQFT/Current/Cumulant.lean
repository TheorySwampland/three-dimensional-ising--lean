module

public import NonGaussianQFT.Current.Basic

/-! A finite current inequality for the fourth cumulant of a weighted spin sum. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- A division-free form of the fourth cumulant bound, with the bubble sum
restricted to the support of the test. Both moments are in current coordinates. -/
def HasCumulantBound (g : Graph V E) : Prop :=
  ∀ (S : Finset V) (f : V → ℝ), (∀ x ∈ S, 0 ≤ f x) →
    let G := g.corr Finset.univ
    let V₂ := ∑ i ∈ S, ∑ j ∈ S, f i * f j * G i j
    let V₄ := ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
      f i * f j * f k * f l * (g.Z Finset.univ (pair i j + pair k l) / g.Z Finset.univ 0)
    V₂ ^ 4 ≤ 9 * (∑ x ∈ S, f x ^ 2) ^ 2 * (∑ x ∈ S, ∑ y ∈ S, G x y ^ 2) *
      (3 * V₂ ^ 2 - V₄)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
