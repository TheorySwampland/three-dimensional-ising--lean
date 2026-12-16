module

public import UniqueCFT.Analysis.Modular.WaveGraph
public import UniqueCFT.Analysis.Modular.Core

/-! A unit real shift in complex modular time is the KMS exchange on
vacuum products. The proof uses the exact bounded graph equations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex ClosedSubmodule
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω : E} {S : StandardSubspace E} {x y u v w : E}

/-- Symmetry of the conjugate-linear graph block in the complex pairing. -/
theorem flip_pairing (S : StandardSubspace E) (x y : E) :
    ⟪flip S x,y⟫_ℂ = ⟪flip S y,x⟫_ℂ := by
  apply Complex.ext
  · exact (flip_symm S x y).trans (real_inner_comm _ _)
  · have h := (flip_symm S x (I • y)).trans (real_inner_comm _ _)
    simp only [inner_real_eq_re_inner, flip_I, inner_smul_right, inner_smul_left, map_neg,
      Complex.conj_I, neg_neg, Complex.I_mul_re, neg_inj] at h
    exact h

/-- The bounded graph criterion for moving a factor through a vacuum
expectation. The vector u is the modular translate of x. -/
theorem graph_exchange (hx : Graph S x y) (hv : Graph S v w)
    (hu : transform S u = x - transform S x) : ⟪y,v⟫_ℂ = ⟪w,u⟫_ℂ := by
  have he : transform S (x+u) = x := by rw [map_add, hu, add_sub_cancel]
  have hg := transform_graph S (x+u)
  rw [he] at hg
  rw [hx.unique hg, flip_pairing, hv.swap.equation, inner_sub_left,
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (transform_selfAdjoint S)).apply_clm,
    he, inner_add_right]
  abel

/-- The two smoothed test vectors have the bounded shift relation. -/
theorem wave_exchange {x : E} (hx : x ∈ S.toClosedSubmodule) (z : ℂ)
    (hv : Graph S v w) :
    ⟪lift S (waveMap (-conj z)) x,v⟫_ℂ = ⟪w,lift S (waveMap (z+1)) x⟫_ℂ := by
  apply graph_exchange (wave_graph S z hx) hv
  rw [← mul_apply_eq_comp, lift_shift, mul_apply_eq_comp, sub_apply, one_apply_eq_self]

/-- A bounded representative is unique because the commutant is cyclic. -/
theorem eq_of_vacuum (h' : Cyclic M.commutant Ω) {A B : E →L[ℂ] E}
    (hA : A ∈ M) (hB : B ∈ M) (he : A Ω = B Ω) : A = B := by
  apply ContinuousLinearMap.ext
  have heq : (A : E → E) = B := by
    apply DenseRange.equalizer h' A.continuous B.continuous
    funext Y
    change A (Y.val Ω) = B (Y.val Ω)
    rw [← mul_apply_eq_comp A, ← mul_apply_eq_comp B,
      VonNeumannAlgebra.mem_commutant_iff.mp Y.property _ hA,
      VonNeumannAlgebra.mem_commutant_iff.mp Y.property _ hB,
      mul_apply_eq_comp, mul_apply_eq_comp, he]
  exact congrFun heq

variable (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) {Y : ℂ → E →L[ℂ] E}

theorem adjoint_family {x : E} (hx : x ∈ localSpace M Ω) (hY : ∀ z, Y z ∈ M)
    (he : ∀ z, Y z Ω = lift (standard h h') (waveMap z) x) (z : ℂ) :
    star (Y z) = Y (-conj z) := by
  apply eq_of_vacuum h' (star_mem (hY z)) (hY _)
  have hg := local_graph h h' (hY z)
  rw [he z] at hg
  rw [he (-conj z)]
  exact hg.unique (wave_graph _ z hx)

theorem kms_family {x : E} (hx : x ∈ localSpace M Ω) (hY : ∀ z, Y z ∈ M)
    (he : ∀ z, Y z Ω = lift (standard h h') (waveMap z) x) (z : ℂ)
    (A : E →L[ℂ] E) (hA : A ∈ M) :
    ⟪Ω,Y z (A Ω)⟫_ℂ = ⟪Ω,A (Y (z+1) Ω)⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left (Y z), ← ContinuousLinearMap.star_eq_adjoint,
    adjoint_family h h' hx hY he z, he, ← ContinuousLinearMap.adjoint_inner_left A (Y (z+1) Ω) Ω,
    ← ContinuousLinearMap.star_eq_adjoint, he]
  exact wave_exchange (S := standard h h') hx z (local_graph h h' hA)

end UniqueCFT.Modular
end
