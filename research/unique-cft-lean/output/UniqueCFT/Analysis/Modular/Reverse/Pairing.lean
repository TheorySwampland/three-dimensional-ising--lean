module

public import UniqueCFT.Analysis.Modular.Borchers.Positive
public import UniqueCFT.Analysis.Modular.Analytic.Dense

/-!
# A converse to strip covariance on a real subspace

A single equality of matrix coefficients tests real-space invariance.
It need only be tested on a cyclic real subspace on which the action
is already known to stay in the larger real space.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Reverse

open Complex Borchers
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S T : StandardSubspace E} {A B : E →L[ℂ] E}

def Edge (S : StandardSubspace E) (A B : E →L[ℂ] E) : Prop :=
  ∀ x ∈ S.toClosedSubmodule, ∀ y ∈ S.toClosedSubmodule,
    ⟪polar S x,A y⟫_ℂ = ⟪x,B (polar S y)⟫_ℂ

theorem edge_of_smooth
    (h : ∀ x ∈ S.toClosedSubmodule, ∀ y ∈ S.toClosedSubmodule,
      ⟪polar S (zeroOperator S x), A (zeroOperator S y)⟫_ℂ =
        ⟪zeroOperator S x, B (polar S (zeroOperator S y))⟫_ℂ) : Edge S A B := by
  have hd := dense_image_of_selfAdjoint S.toClosedSubmodule (zeroOperator S)
    (zeroOperator_selfAdjoint S) (zeroOperator_injective S) (fun _ hx => zeroOperator_mem S hx)
  intro x hx y hy
  refine closure_minimal ?_
    (isClosed_eq ((polar S).continuous.inner continuous_const)
      (continuous_id.inner continuous_const)) (hd x hx)
  rintro _ ⟨u,hu,rfl⟩
  refine closure_minimal ?_
    (isClosed_eq (continuous_const.inner A.continuous)
      (continuous_const.inner (B.continuous.comp (polar S).continuous))) (hd y hy)
  rintro _ ⟨v,hv,rfl⟩
  exact h u hu v hv

theorem Edge.reflect_at (h : Edge S A B) {y : E} (hy : y ∈ S.toClosedSubmodule)
    (ha : A y ∈ S.toClosedSubmodule) : A y = Borchers.reflect S B y := by
  apply test_ext S
  intro x hx
  have hx' := zeroOperator_mem S hx
  rw [inner_reflect, ← h _ hx' y hy]
  apply Complex.ext
  · exact (Complex.conj_re _).symm
  · have hz := ClosedSubmodule.mem_symplComp_iff.mp (polar_mem (S := S) hx') _ ha
    have hh : (⟪polar S (zeroOperator S x),A y⟫_ℂ).im = 0 := by
      rw [← inner_conj_symm, Complex.conj_im, hz, neg_zero]
    rw [Complex.conj_im, hh, neg_zero]

theorem Edge.mem_of_reflect (h : Edge S A B) (he : A = Borchers.reflect S B)
    {y : E} (hy : y ∈ S.toClosedSubmodule) : A y ∈ S.toClosedSubmodule := by
  apply polar_mem_iff.mp
  apply ClosedSubmodule.mem_symplComp_iff.mpr
  intro x hx
  have hh := h x hx y hy
  rw [he, inner_reflect] at hh
  have hr := congrArg Complex.im hh
  rw [Complex.conj_im] at hr
  rw [he, reflect_apply, polar_twice]
  linarith

theorem Edge.transfer (h : Edge S A B) (ht : T.toClosedSubmodule ≤ S.toClosedSubmodule)
    (ha : ∀ y ∈ T.toClosedSubmodule, A y ∈ S.toClosedSubmodule) :
    A = Borchers.reflect S B ∧ ∀ y ∈ S.toClosedSubmodule, A y ∈ S.toClosedSubmodule := by
  have he : A = Borchers.reflect S B := by
    apply smooth_ext T
    intro x hx
    have hx' := zeroOperator_mem T hx
    exact h.reflect_at (ht hx') (ha _ hx')
  exact ⟨he, fun _ hy => h.mem_of_reflect he hy⟩

end UniqueCFT.Modular.Reverse
end
