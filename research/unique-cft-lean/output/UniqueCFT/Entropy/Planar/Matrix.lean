module

public import UniqueCFT.Entropy.Planar.FiniteUnits
public import UniqueCFT.Entropy.Planar.Matrix.Stage
public import UniqueCFT.Entropy.Planar.Matrix.Exhaustion
public import UniqueCFT.Entropy.Planar.Diagonal.Hull
public import UniqueCFT.Entropy.WordDual

/-! Internal matrix approximation for the planar algebra. The finite
factors are contained in the original algebra even in the presence of
a commuting multiplicity record. No direct-integral decomposition is
assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open Filter PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] {X : VonNeumannAlgebra H} {S : ℕ → VonNeumannAlgebra H}
    {U : Set ℂ → Operators H} {A : Set ℂ}

theorem CountableMatrix.stage (d : CountableMatrix X) (n : ℕ) :
    ∃ F : VonNeumannAlgebra H, F ≤ X ∧ Factor F ∧ d.Resolves (n+1) F := by
  obtain ⟨I, ht, hi, hd, u, hm, hs, hp, hu, hr⟩ := d.exists_entries (n+1)
  obtain ⟨F, hf, hf', hF⟩ := factor_of_units u hm hs hp hu
  exact ⟨F, hf, hf', hr _ hF⟩

/-- A region with only scalar generators is already a size-one factor. -/
theorem factor_of_scalar (h : ∀ x ∈ U A, ∃ c : ℂ, x = c • (1 : Op H)) :
    Factor (algebra U A) := by
  obtain ⟨F, hf, hf', _⟩ := factor_of_units (S := algebra U A) (fun _ _ : Unit => (1 : Op H))
    (fun _ _ => one_mem _) (fun _ _ => star_one _) (by simp) (by simp)
  rwa [← le_antisymm hf (algebra_le_of_scalars h F)]

theorem approximable_of_scalar (h : ∀ x ∈ U A, ∃ c : ℂ, x = c • (1 : Op H)) :
    Approximable (algebra U A) := (factor_of_scalar h).approximable

variable [TopologicalSpace.SeparableSpace H]

theorem CountableMatrix.approximable (d : CountableMatrix X) : Approximable X :=
  d.approximable_of_resolves d.stage

/-- The finite factors still live in the corresponding individual
window after diagonalizing the two levels of approximation. -/
theorem internal_matrices (ha : ∀ n, Nonempty (CountableMatrix (S n)))
    (hs : ∀ n, S n ≤ X) (hx : X ≤ limitHull S) :
    ∃ F : ℕ → VonNeumannAlgebra H, (∀ n, F n ≤ S n) ∧ Matrices atTop F X :=
  exists_matrices_of_limitHull (fun n => (ha n).some.approximable) hs hx

theorem approximable (ha : ∀ n, Nonempty (CountableMatrix (S n)))
    (hs : ∀ n, S n ≤ X) (hx : X ≤ limitHull S) : Approximable X := by
  obtain ⟨F, _, hf⟩ := internal_matrices ha hs hx
  exact ⟨F, hf⟩

/-- A generation criterion for the matrix hypothesis on a spatial net.
The empty region is treated separately so it needs no infinite units. -/
theorem planarLocal_of_matrices (hm : Monotone U) (hs : ∀ A, ∀ x ∈ U A, star x ∈ U A)
    (hc : ∀ {A B}, Disjoint A B → ∀ x ∈ U A, ∀ y ∈ U B, x * y = y * x)
    (h₀ : ∀ x ∈ U ∅, ∃ c : ℂ, x = c • (1 : Op H))
    (h : ∀ A, IsOpen A → Bornology.IsBounded A → A.Nonempty →
      ∃ T : ℕ → VonNeumannAlgebra H, (∀ n, Nonempty (CountableMatrix (T n))) ∧
        (∀ n, T n ≤ algebra U A) ∧ algebra U A ≤ limitHull T) :
    Sweep.PlanarLocal (algebra U) := by
  apply planarLocal hm hs hc
  intro A ho hb
  rcases A.eq_empty_or_nonempty with hA | hA
  · subst A
    exact approximable_of_scalar h₀
  · obtain ⟨T, ha, hi, hl⟩ := h A ho hb hA
    exact approximable ha hi hl

end UniqueCFT.Entropy.Planar
end
