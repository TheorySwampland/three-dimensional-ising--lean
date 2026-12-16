module

public import UniqueCFT.Entropy.Planar.Net
public import UniqueCFT.Entropy.Planar.Diagonal.Approx
public import UniqueCFT.Entropy.Planar.Matrix.Definition

/-! Exhaustion can be checked on the unital generators of a spatial
net. Fixed tests need only enter the moving algebra eventually. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open Filter PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : ℕ → VonNeumannAlgebra H} {U : Set ℂ → Operators H} {A : Set ℂ}

theorem algebra_le_limitHull (h : ∀ x ∈ U A, Approx S x) :
    algebra U A ≤ limitHull S :=
  algebra_le.mpr fun x hx => mem_limitHull.mpr (Set.subset_centralizer_centralizer (h x hx))

theorem algebra_le_limitHull_of_eventual (h : ∀ x ∈ U A, ∀ᶠ n in atTop, x ∈ S n) :
    algebra U A ≤ limitHull S :=
  algebra_le_limitHull fun x hx => Approx.of_eventual (h x hx)

theorem algebra_le_of_scalars (h : ∀ x ∈ U A, ∃ c : ℂ, x = c • (1 : Op H))
    (T : VonNeumannAlgebra H) : algebra U A ≤ T := by
  apply algebra_le.mpr
  intro x hx
  obtain ⟨c, rfl⟩ := h x hx
  exact T.toStarSubalgebra.smul_mem (one_mem T) c

end UniqueCFT.Entropy.Planar
end
