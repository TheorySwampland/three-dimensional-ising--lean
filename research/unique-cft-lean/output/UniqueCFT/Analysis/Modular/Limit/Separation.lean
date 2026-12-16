module

public import UniqueCFT.Analysis.Modular.Limit.Compression
public import UniqueCFT.Analysis.Modular.Algebra
import Mathlib.Tactic.Module

/-! Standardness at the limiting algebra. A separating real vacuum
space rules out an unused part of the commutant orbit. The argument
only needs the fixed-point obstruction of the bounded compression. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open ClosedSubmodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω : E}

theorem separating_of_no_fixed {K : ClosedSubmodule ℝ E}
    (h : ∀ x, compression K x = x → x = 0) : K ⊓ K.mulI = ⊥ := by
  apply bot_unique
  intro x hx
  rw [mem_bot]
  apply h
  rw [compression_apply, proj_eq_self.mpr hx.1, proj_eq_self.mpr hx.2]
  module

/-- The algebraic commutant orbit as a complex subspace. -/
private def rightSpace (M : VonNeumannAlgebra E) (Ω : E) : Submodule ℂ E where
  carrier := Set.range fun B : M.commutant => (B.val : E →L[ℂ] E) Ω
  zero_mem' := ⟨⟨0,zero_mem _⟩,rfl⟩
  add_mem' := by
    rintro _ _ ⟨A,rfl⟩ ⟨B,rfl⟩
    exact ⟨⟨_,add_mem A.property B.property⟩,rfl⟩
  smul_mem' := by
    rintro c _ ⟨A,rfl⟩
    exact ⟨⟨_,M.commutant.toStarSubalgebra.smul_mem A.property c⟩,rfl⟩

private theorem support_mem (M : VonNeumannAlgebra E) (Ω : E) :
    (rightSpace M Ω).topologicalClosure.starProjection ∈ M := by
  apply (VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection M).mpr
  intro X hX
  rw [Module.End.mem_invtSubmodule, Submodule.range_starProjection]
  intro x hx
  refine closure_minimal ?_ ((rightSpace M Ω).isClosed_topologicalClosure.preimage
    X.continuous) hx
  rintro _ ⟨A,rfl⟩
  exact subset_closure (show X (A.val Ω) ∈ (rightSpace M Ω : Set E) from
    ⟨⟨_,mul_mem hX A.property⟩,rfl⟩)

theorem cyclic_dual_of_separating (h : Cyclic M Ω)
    (hs : localSpace M Ω ⊓ (localSpace M Ω).mulI = ⊥) : Cyclic M.commutant Ω := by
  let S : StandardSubspace E := ⟨localSpace M Ω,hs,space_cyclic h⟩
  let P := (rightSpace M Ω).topologicalClosure.starProjection
  have hp : P ∈ M := support_mem M Ω
  have he : P Ω = Ω := Submodule.starProjection_eq_self_iff.mpr
    (subset_closure (show Ω ∈ (rightSpace M Ω : Set E) from ⟨⟨1,one_mem _⟩,rfl⟩))
  have hstar : star P = P := (isSelfAdjoint_starProjection _).star_eq
  intro x
  refine closure_minimal ?_ (rightSpace M Ω).isClosed_topologicalClosure (h x)
  rintro _ ⟨A,rfl⟩
  have hg : Graph S ((star A.val * (1-P)) Ω) (star (star A.val * (1-P)) Ω) :=
    split_vacuum (mul_mem (star_mem A.property) (sub_mem (one_mem _) hp)) Ω
  rw [mul_apply_eq_comp,sub_apply,one_apply_eq_self,he,sub_self,map_zero,
    star_mul,star_sub,star_one,hstar,star_star,mul_apply_eq_comp,sub_apply,one_apply_eq_self] at hg
  exact Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp hg.zero_left).symm

end UniqueCFT.Modular
end
