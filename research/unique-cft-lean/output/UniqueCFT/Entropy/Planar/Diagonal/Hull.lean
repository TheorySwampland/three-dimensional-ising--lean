module

public import UniqueCFT.Entropy.Planar.Diagonal.Select

/-! Internal matrix approximation from finite vector tests and from a
two-stage sequence of approximable subalgebras. The diagonal sequence
keeps every index of the outer sequence, including any geometric
support attached to that index. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter TopologicalSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] {S : ℕ → VonNeumannAlgebra H} {X : VonNeumannAlgebra H}

theorem EventualFinite.matrices (h : EventualFinite S X)
    (hs : ∀ n, S n ≤ X) (h₀ : ∀ n, ∃ A : VonNeumannAlgebra H, Factor A ∧ A ≤ S n) :
    ∃ A : ℕ → VonNeumannAlgebra H, (∀ n, A n ≤ S n) ∧ Matrices atTop A X := by
  obtain ⟨a,ha,hg⟩ := exists_clipped_generators X
  obtain ⟨A,hA,hsub,ht⟩ := h.select h₀ a ha
  have hh : X ≤ limitHull A := hg _ fun i =>
    mem_limitHull.mpr (Set.subset_centralizer_centralizer (ht i))
  exact ⟨A,hsub,hA,fun n => (hsub n).trans (hs n),limitHull.approx hh⟩

theorem FiniteApprox.approximable (h : FiniteApprox X) : Approximable X := by
  obtain ⟨A,_,hA⟩ := h.eventual.matrices (fun _ => le_rfl) (fun _ => h.factor)
  exact ⟨A,hA⟩

theorem finiteApprox_iff_approximable : FiniteApprox X ↔ Approximable X :=
  ⟨FiniteApprox.approximable,Approximable.finiteApprox⟩

theorem exists_matrices_of_limitHull (ha : ∀ n, Approximable (S n)) (hs : ∀ n, S n ≤ X)
    (hx : X ≤ limitHull S) :
    ∃ A : ℕ → VonNeumannAlgebra H, (∀ n, A n ≤ S n) ∧ Matrices atTop A X :=
  (eventualFinite_of_limitHull (fun n => (ha n).finiteApprox) hx).matrices hs
    (fun n => (ha n).finiteApprox.factor)

theorem approximable_of_limitHull (ha : ∀ n, Approximable (S n)) (hs : ∀ n, S n ≤ X)
    (hx : X ≤ limitHull S) : Approximable X := by
  obtain ⟨A,_,hA⟩ := exists_matrices_of_limitHull ha hs hx
  exact ⟨A,hA⟩

end UniqueCFT.Entropy.PulseWord.Algebra
end
