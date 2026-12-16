module

public import UniqueCFT.Lattice.ExternalField.LocalProduct
public import UniqueCFT.Lattice.ExternalField.PinnedEvent

/-!
# Products of local tests under fixed boundary conditions

Uniform estimates on unconditioned finite-field averages pass to a
finite collection of pinned spins. Each factor on the right is a
marginal of the same pinned law.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open Filter Topology

variable {V ι : Type*} [Fintype V] {J : V → V → ℝ} {I : Finset ι}
  {S : ι → Finset V} {C : ℝ}

/-- Product comparison without changing the graph or the constant. -/
theorem pinnedAverage_prod_le (h : ∀ f, SpinProductBound J f I S C)
    (g : V → ℝ) (U : Finset V) (w : ↥U → Bool)
    (F : ι → (V → Bool) → ℝ) (lF : ∀ i ∈ I, SpinLocal (S i) (F i))
    (hF : ∀ i ∈ I, ∀ σ, 0 ≤ F i σ) :
    pinnedAverage J g U w (fun σ => ∏ i ∈ I, F i σ) ≤
      C ^ I.card * ∏ i ∈ I, pinnedAverage J g U w (F i) := by
  have ht := tendsto_pinnedAverage J g U w
  apply le_of_tendsto_of_tendsto (ht _)
    (tendsto_const_nhds.mul (tendsto_finsetProd I fun i _ => ht (F i)))
  exact Eventually.of_forall fun t => h (g + patternField U w t) F lF hF

/-- Joint event version, including arbitrary patterns that overlap the
observed pieces. -/
theorem pinnedProb_joint_le (h : ∀ f, SpinProductBound J f I S C)
    (g : V → ℝ) (U : Finset V) (w : ↥U → Bool)
    (A : ι → Set (V → Bool)) (hA : ∀ i ∈ I, EventLocal (S i) (A i)) :
    pinnedProb J g U w (⋂ i ∈ I, A i) ≤ C ^ I.card * ∏ i ∈ I, pinnedProb J g U w (A i) := by
  have ht := tendsto_pinnedProb J g U w
  apply le_of_tendsto_of_tendsto (ht _)
    (tendsto_const_nhds.mul (tendsto_finsetProd I fun i _ => ht (A i)))
  exact Eventually.of_forall fun t =>
    (h (g + patternField U w t)).joint A (fun i hi => hA i hi)

end UniqueCFT.Mixing
end
