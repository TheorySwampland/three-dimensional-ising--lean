module

public import UniqueCFT.Analysis.Modular.Generation.Family

/-! Dense smoothing of the real vacuum orbit. All closure operations
are taken in the underlying Hilbert space, so this step does not require
density of the operators in an operator topology. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω : E} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}

/-- Smoothing the vacuum vectors of self-adjoint operators suffices,
provided the image of the entire real space is dense there. -/
theorem smoothCore_of_dense (G : E →L[ℂ] E)
    (hd : ∀ x ∈ localSpace M Ω, x ∈ closure (G '' (localSpace M Ω : Set E)))
    (hF : ∀ A ∈ M, IsSelfAdjoint A →
      ∃ F, SmoothFamily h h' F ∧ F 0 Ω = G (A Ω)) :
    SmoothCore h h' := by
  let V := {x : E | ∃ F, SmoothFamily h h' F ∧ F 0 Ω = x}
  have hs : G '' (realOrbit M Ω : Set E) ⊆ V := by
    rintro _ ⟨_, ⟨A, hA, ha, rfl⟩, rfl⟩
    exact hF A hA ha
  have hg : G '' (localSpace M Ω : Set E) ⊆ closure V :=
    (image_closure_subset_closure_image G.continuous).trans (closure_mono hs)
  intro x hx
  have hv := closure_minimal hg isClosed_closure (hd x hx)
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp hv
  choose F hfamily he using (show ∀ n, ∃ F, SmoothFamily h h' F ∧ F 0 Ω = u n from hu)
  exact ⟨F, hfamily, by simpa only [he] using ht⟩

/-- Restriction of an injective self-adjoint operator to a closed
invariant real subspace has dense image in that subspace. -/
theorem dense_image_of_selfAdjoint (S : ClosedSubmodule ℝ E) (G : E →L[ℂ] E)
    (ha : IsSelfAdjoint G) (hinj : Function.Injective G)
    (hpres : ∀ x ∈ S, G x ∈ S) (x : E) (hx : x ∈ S) :
    x ∈ closure (G '' (S : Set E)) := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let T := S.toSubmodule
  let H : T →L[ℝ] T := (G.restrictScalars ℝ).restrict (p := T) (q := T) hpres
  have : CompleteSpace T := S.isClosed.completeSpace_coe
  have hi : Function.Injective H := by
    intro y z he
    exact Subtype.ext (hinj (congrArg Subtype.val he))
  have hh : IsSelfAdjoint H := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro y z
    exact congrArg Complex.re
      ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ha).apply_clm y.val z.val)
  have hd : DenseRange H := by
    change Dense (LinearMap.range H.toLinearMap : Set T)
    rw [Submodule.dense_iff_topologicalClosure_eq_top,
      ← Submodule.orthogonal_orthogonal_eq_closure, ContinuousLinearMap.orthogonal_range,
      ← ContinuousLinearMap.star_eq_adjoint, hh.star_eq, LinearMap.ker_eq_bot.mpr hi]
    exact Submodule.bot_orthogonal_eq_top
  have hs : T.subtypeL '' Set.range H ⊆ G '' (S : Set E) := by
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y.val, y.property, rfl⟩
  exact closure_mono hs (image_closure_subset_closure_image T.subtypeL.continuous
    ⟨⟨x, hx⟩, hd _, rfl⟩)

/-- A convenient criterion for the operator obtained from a real
spectral multiplier. -/
theorem smoothCore_of_selfAdjoint (G : E →L[ℂ] E) (ha : IsSelfAdjoint G)
    (hinj : Function.Injective G)
    (hpres : ∀ x ∈ localSpace M Ω, G x ∈ localSpace M Ω)
    (hF : ∀ A ∈ M, IsSelfAdjoint A →
      ∃ F, SmoothFamily h h' F ∧ F 0 Ω = G (A Ω)) :
    SmoothCore h h' :=
  smoothCore_of_dense G (dense_image_of_selfAdjoint _ G ha hinj hpres) hF

end UniqueCFT.Modular
end
