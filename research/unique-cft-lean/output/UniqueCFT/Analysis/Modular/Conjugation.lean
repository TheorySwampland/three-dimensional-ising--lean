module

public import UniqueCFT.Analysis.Modular.Polar
public import UniqueCFT.Analysis.Modular.Vacuum

/-! The polar antiunitary exchanges the standard subspace with its
symplectic complement, fixes the vacuum and commutes with the modular
unitaries. These are statements about the real subspaces. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex ClosedSubmodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : StandardSubspace E)

theorem flip_polar (x : E) : flip S (polar S x) = modulus S x := by
  refine (modulus_dense S).induction ?_ (isClosed_eq
    ((flip S).continuous.comp (polar S).continuous) (modulus S).continuous) x
  rintro _ ⟨y,rfl⟩
  rw [polar_modulus, modulus_flip]

theorem polar_complement (x : E) : polar S.symplComp x = polar S x := by
  refine (modulus_dense S).induction ?_ (isClosed_eq
    (polar S.symplComp).continuous (polar S).continuous) x
  rintro _ ⟨y,rfl⟩
  rw [polar_modulus]
  conv_lhs => rw [← modulus_complement S]
  rw [polar_modulus, flip_complement]

theorem polar_motion (t : ℝ) (x : E) :
    polar S (motion S t x) = motion S t (polar S x) := by
  let B := (polarReal S).toContinuousLinearMap
  apply intertwine_motion (S := S) (T := S) (B := B)
  intro n y
  have he : polar S (generator S n y) = generator S.symplComp n (polar S y) :=
    intertwine_cfc (B := B) (S := S) (T := S.symplComp)
      (polar_transform S) (frequency_continuous n) y
  change polar S (I • generator S n y) = I • generator S n (polar S y)
  rw [map_smulₛₗ, Complex.conj_I, he, generator_complement, neg_apply, neg_smul, smul_neg, neg_neg]

variable {S} {x y : E}

theorem Graph.polar_pair (h : Graph S x y) :
    Graph S.symplComp (polar S x) (polar S y) := by
  rw [graph_iff, flip_complement, flip_complement, flip_polar, flip_polar,
    ← polar_transform, ← polar_transform, ← map_sub, ← map_sub,
    ← h.equation, ← h.swap.equation, polar_flip, polar_flip]
  exact ⟨rfl,rfl⟩

theorem polar_mem (hx : x ∈ S.toClosedSubmodule) :
    polar S x ∈ S.toClosedSubmodule.symplComp := by
  have h := (Graph.fixed hx).polar_pair.1
  have h₂ := S.symplComp.toClosedSubmodule.smul_mem (1/2 : ℝ) h
  rwa [show (1/2 : ℝ) • (polar S x + polar S x) = polar S x by module] at h₂

theorem polar_mem_iff :
    polar S x ∈ S.toClosedSubmodule.symplComp ↔ x ∈ S.toClosedSubmodule := by
  refine ⟨fun hx => ?_, polar_mem⟩
  have h := polar_mem (S := S.symplComp) hx
  change polar S.symplComp (polar S x) ∈ S.toClosedSubmodule.symplComp.symplComp at h
  rwa [polar_complement, polar_twice, symplComp_symplComp_eq] at h

theorem polar_vacuum (h : x ∈ S.toClosedSubmodule) (hk : x ∈ S.toClosedSubmodule.symplComp) :
    polar S x = x := by
  have he : modulus S x = (1/2 : ℝ) • x := by
    rw [modulus, cfc_eigen (transform_selfAdjoint S) (vacuum_eigen h hk) (by fun_prop)]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← sq, Real.sqrt_sq (by norm_num)]
  have hf := (Graph.fixed h).equation
  rw [vacuum_eigen h hk, show x - (1/2 : ℝ) • x = (1/2 : ℝ) • x by module] at hf
  have ht := polar_modulus S x
  rw [he, hf, ← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal] at ht
  exact (smul_right_injective E (by norm_num : ((1/2 : ℝ) : ℂ) ≠ 0)) ht

end UniqueCFT.Modular
end
