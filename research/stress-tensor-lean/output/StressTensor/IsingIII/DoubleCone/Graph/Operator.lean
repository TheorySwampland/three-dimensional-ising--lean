module

public import StressTensor.IsingIII.DoubleCone.Graph.Preservation

/-! Domain and action of transported partial operators. Affiliation is
stated with the same algebra conjugation as magnetic covariance. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Graph

open UniqueCFT.Geometry.Wedge (conjugate)
open StressTensor.IsingIII.RealTime.Schur

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {V : E ≃ₗᵢ[ℂ] E} {S T : E →ₗ.[ℂ] E}

/-- The graph correspondence acts on the full operator domains. -/
theorem Transport.domain_iff (h : Transport V S.graph T.graph) (x : E) :
    x ∈ S.domain ↔ V x ∈ T.domain := by
  rw [LinearPMap.mem_domain_iff, LinearPMap.mem_domain_iff]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨V y, (h x y).mp hy⟩
  · rintro ⟨z, hz⟩
    exact ⟨V.symm z, (h x _).mpr (by rwa [V.apply_symm_apply])⟩

private theorem apply_of_pair {x y : E} (hx : x ∈ T.domain) (h : (x, y) ∈ T.graph) :
    T ⟨x, hx⟩ = y := by
  obtain ⟨u, he, hu⟩ := T.mem_graph_iff.mp h
  have he' : u = ⟨x, hx⟩ := Subtype.ext he
  rw [← he']
  exact hu

theorem Transport.intertwine (h : Transport V S.graph T.graph) (x : S.domain) :
    T ⟨V x.val, (h.domain_iff x.val).mp x.property⟩ = V (S x) :=
  apply_of_pair _ ((h x.val (S x)).mp (S.mem_graph x))

theorem preserves_iff_commutes (T : E →ₗ.[ℂ] E) (A : E →L[ℂ] E) :
    Preserves T.graph A ↔
      ∀ x : T.domain, ∃ hx : A x.val ∈ T.domain, T ⟨A x.val, hx⟩ = A (T x) := by
  constructor
  · intro h x
    have hp : (A x.val, A (T x)) ∈ T.graph := h _ (T.mem_graph x)
    exact ⟨LinearPMap.mem_domain_of_mem_graph hp, apply_of_pair _ hp⟩
  · intro h z hz
    obtain ⟨x, rfl⟩ := T.mem_graph_iff'.mp hz
    obtain ⟨hx, he⟩ := h x
    change (A x.val, A (T x)) ∈ T.graph
    rw [← he]
    exact T.mem_graph ⟨A x.val, hx⟩

variable [CompleteSpace E] {M N : VonNeumannAlgebra E}

theorem Transport.affiliated_conjugate (h : Transport V S.graph T.graph)
    (hM : conjugate V M = N) :
    SymmetricGraph.Affiliated (SymmetricGraph.graph S) M ↔
      SymmetricGraph.Affiliated (SymmetricGraph.graph T) N := by
  rw [← hM]
  exact h.affiliated_represent M

theorem Transport.pullback (h : Transport V S.graph T.graph) (hM : conjugate V M = N)
    (hT : SymmetricGraph.Affiliated (SymmetricGraph.graph T) N) :
    ∀ A ∈ M.commutant, ∀ x : S.domain, ∃ hx : A x.val ∈ S.domain, S ⟨A x.val, hx⟩ = A (S x) := by
  intro A ha
  apply (preserves_iff_commutes S A).mp
  exact (affiliated_iff_preserves S M).mp ((h.affiliated_conjugate hM).mpr hT) A ha

end StressTensor.IsingIII.DoubleCone.Graph
end
