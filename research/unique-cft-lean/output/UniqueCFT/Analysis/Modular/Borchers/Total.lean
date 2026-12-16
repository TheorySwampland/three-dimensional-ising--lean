module

public import UniqueCFT.Analysis.Modular.Borchers.Orbit
import Mathlib.Tactic.Module

/-!
# Testing on the Gaussian real vectors

Cyclicity makes the complex span of the real vectors dense.
Gaussian smoothing preserves totality, so the two real test variables
in a strip coefficient determine the entire operator.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

namespace Borchers

variable (S : StandardSubspace E)

/-- Continuous complex-linear maps are determined by their values
on the smoothed real subspace. -/
theorem smooth_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A B : E →L[ℂ] F}
    (h : ∀ x ∈ S.toClosedSubmodule, A (zeroOperator S x) = B (zeroOperator S x)) : A = B := by
  apply ContinuousLinearMap.ext
  intro u
  refine (zeroOperator_dense S).induction ?_ (isClosed_eq A.continuous B.continuous) u
  rintro _ ⟨z,rfl⟩
  refine (Graph.dense S).induction ?_ (isClosed_eq
    (A.continuous.comp (zeroOperator S).continuous)
    (B.continuous.comp (zeroOperator S).continuous)) z
  rintro x ⟨y,hy⟩
  obtain ⟨v,hv,he⟩ := mem_mulI_iff.mp hy.2
  have ha : A (zeroOperator S (x-y)) = B (zeroOperator S (x-y)) := by
    rw [he, map_smul, map_smul, map_smul, h v hv]
  have hb := h _ hy.1
  simp only [map_sub, map_add] at ha hb
  have hh := congrArg₂ (· + ·) hb ha
  rw [add_add_sub_cancel, add_add_sub_cancel] at hh
  exact (smul_right_injective F (by norm_num : (2 : ℂ) ≠ 0)) (by simpa only [two_smul])

theorem test_ext {u v : E}
    (h : ∀ x ∈ S.toClosedSubmodule,
      ⟪polar S (zeroOperator S x), u⟫_ℂ = ⟪polar S (zeroOperator S x), v⟫_ℂ) : u = v := by
  have he : innerSL ℂ (polar S u) = innerSL ℂ (polar S v) := by
    apply smooth_ext S
    intro x hx
    have hi (w : E) : ⟪polar S w, zeroOperator S x⟫_ℂ =
        ⟪polar S (zeroOperator S x), w⟫_ℂ := by
      have hj : ⟪polar S w, polar S (polar S (zeroOperator S x))⟫_ℂ =
          ⟪polar S (zeroOperator S x), w⟫_ℂ := conjugation_inner S _ _
      rwa [polar_twice] at hj
    exact (hi u).trans ((h x hx).trans (hi v).symm)
  apply (polar S).injective
  exact ext_inner_right ℂ fun x => DFunLike.congr_fun he x

theorem intertwine_of_test (A B : E →L[ℂ] E) (t : ℝ)
    (h : ∀ x ∈ S.toClosedSubmodule, ∀ y ∈ S.toClosedSubmodule,
      ⟪polar S (orbit S t x), A (orbit S t y)⟫_ℂ =
        ⟪polar S (zeroOperator S x), B (zeroOperator S y)⟫_ℂ) (u : E) :
    A (motion S t u) = motion S t (B u) := by
  let L := (motion S (-t)).toContinuousLinearMap.comp
    (A.comp (motion S t).toContinuousLinearMap)
  have he : L = B := by
    refine smooth_ext S fun y hy => test_ext S fun x hx => ?_
    have ht := h x hx y hy
    rw [orbit_base, orbit_base, polar_motion] at ht
    refine Eq.trans ?_ ht
    change ⟪_, motion S (-t) (A (motion S t (zeroOperator S y)))⟫_ℂ = _
    rw [← (motion S t).inner_map_map, ← motion_add, add_neg_cancel, motion_zero]
  have ht : motion S (-t) (A (motion S t u)) = B u := DFunLike.congr_fun he u
  rw [← ht, ← motion_add, add_neg_cancel, motion_zero]

/-- Conjugation of a bounded operator by the modular antiunitary. -/
def reflect (A : E →L[ℂ] E) : E →L[ℂ] E :=
  (polar S).toContinuousLinearMap.comp (A.comp (polar S).toContinuousLinearMap)

theorem reflect_apply (A : E →L[ℂ] E) (x : E) :
    reflect S A x = polar S (A (polar S x)) := rfl

theorem inner_reflect (A : E →L[ℂ] E) (x y : E) :
    ⟪polar S x, reflect S A y⟫_ℂ = conj ⟪x, A (polar S y)⟫_ℂ := by
  rw [inner_conj_symm]
  exact conjugation_inner S _ _

end Borchers

end UniqueCFT.Modular
end
