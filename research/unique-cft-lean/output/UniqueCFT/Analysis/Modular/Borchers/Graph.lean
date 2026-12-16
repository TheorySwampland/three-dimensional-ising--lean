module

public import UniqueCFT.Analysis.Modular.Conjugation

/-!
# Symmetry of the positive part of the Tomita graph

The graph gives two bounded resolvent equations. They allow us to move
the positive square root across a scalar product without introducing
an unbounded operator or restricting a core.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {S : StandardSubspace E} {x y u v : E}

/-- The first equation implies the second one by injectivity of the
bounded transform. -/
theorem graph_of_flip (h : flip S y = x - transform S x) : Graph S x y := by
  refine graph_iff.mpr ⟨h, transform_injective S ?_⟩
  have he := congrArg (flip S) h
  rw [flip_flip, map_sub, flip_transform, transform_complement, sub_sub_cancel] at he
  rw [map_sub, he]

theorem Graph.modulus_polar (h : Graph S x y) :
    modulus S (polar S y) = x - transform S x := by
  rw [← flip_polar, polar_twice, h.equation]

theorem Graph.modulus_eq (h : Graph S x y) :
    modulus S x = transform S (polar S y) := by
  rw [← polar_flip, h.swap.equation, map_sub, polar_transform, transform_complement,
    sub_sub_cancel]

/-- The positive graph consists of pairs `(x, J y)` with `(x,y)` in
the Tomita graph. Its symmetry is a bounded calculation. -/
theorem Graph.inner_polar (h : Graph S x y) (k : Graph S u v) :
    ⟪x, polar S v⟫_ℂ = ⟪polar S y, u⟫_ℂ := by
  have hb : IsSelfAdjoint (modulus S) := (cfc_star _ _).symm
  have hm := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hb).apply_clm
  have hc := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (transform_selfAdjoint S)).apply_clm
  have he := hm (polar S y) (polar S v)
  rw [h.modulus_polar, k.modulus_polar, inner_sub_left, inner_sub_right, hc,
    ← k.modulus_eq, ← hm, h.modulus_eq, hc] at he
  exact sub_left_injective he

omit [CompleteSpace E] in
/-- A complex-linear map preserving the real subspace preserves the
whole Tomita graph. -/
theorem Graph.map_of_invariant (h : Graph S x y) (A : E →L[ℂ] E)
    (ha : ∀ z ∈ S.toClosedSubmodule, A z ∈ S.toClosedSubmodule) :
    Graph S (A x) (A y) := by
  refine ⟨by rw [← map_add]; exact ha _ h.1, ?_⟩
  obtain ⟨z, hz, he⟩ := mem_mulI_iff.mp h.2
  rw [← map_sub, he, map_smul]
  exact mulI_mem (ha _ hz)

/-- Boundary identity for any bounded operator preserving the real subspace. -/
theorem Graph.inner_invariant (h : Graph S x (polar S y)) (k : Graph S u (polar S v))
    (A : E →L[ℂ] E) (ha : ∀ z ∈ S.toClosedSubmodule, A z ∈ S.toClosedSubmodule) :
    ⟪A (polar S y), v⟫_ℂ = ⟪polar S u, A x⟫_ℂ := by
  have he := (h.swap.map_of_invariant A ha).inner_polar k
  rw [polar_twice] at he
  refine he.trans ?_
  have hj : ⟪polar S (A x), polar S (polar S u)⟫_ℂ = ⟪polar S u, A x⟫_ℂ :=
    conjugation_inner S _ _
  rwa [polar_twice] at hj

end UniqueCFT.Modular
end
