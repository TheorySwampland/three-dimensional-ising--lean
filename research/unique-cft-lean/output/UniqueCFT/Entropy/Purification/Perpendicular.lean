module

public import UniqueCFT.Entropy.Purification.Block

/-! A vector perpendicular to both trial graphs has first coordinate
perpendicular to the algebra orbit of the source. The test in the
commutant is the off-diagonal block of an orbit projection. This avoids
any cyclicity requirement on a possibly singular vacuum state. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Purification

open Amplification
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} [Fintype ι] {M : VonNeumannAlgebra H}
    {ξ y : H} {η z : Space ι H} {t p u : ℝ}

private theorem direct_perp
    (h : ∀ X : ↥M, (⟪pair y z, direct ξ η t p X.val⟫_ℂ).re = 0) :
    pair (t • y) (Real.sqrt (t*p) • η) ∈ (relation M ξ z).topologicalClosureᗮ := by
  rw [Submodule.orthogonal_closure]
  apply Submodule.mem_orthogonal_iff_re_inner_eq_zero'.mpr
  rintro _ ⟨X,hX,rfl⟩
  have he := h ⟨X,hX⟩
  change (⟪pair (t • y) (Real.sqrt (t*p) • η), pair (X ξ) (diag ι X z)⟫_ℂ).re = 0
  have he' : (⟪diag ι X z, η⟫_ℂ).re = (⟪η, diag ι X z⟫_ℂ).re :=
    inner_re_symm (𝕜 := ℂ) (diag ι X z) η
  simp only [direct, inner_pair, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul] at he ⊢
  rw [diag_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    he'] at he
  exact he

private theorem dual_perp
    (h : ∀ B : ↥(intertwiners ι M), (⟪pair y z, dual ξ η u p B.val⟫_ℂ).re = 0) :
    u * (⟪y, offDiagonal M ξ z η⟫_ℂ).re =
      Real.sqrt (u*p) * ‖(relation M ξ z).topologicalClosureᗮ.starProjection (pair ξ 0)‖ ^ 2 := by
  rw [← block_positive]
  have he := h ⟨offDiagonal M ξ z, offDiagonal_mem _ _ _⟩
  have he' : (⟪offDiagonal M ξ z z, ξ⟫_ℂ).re = (⟪ξ, offDiagonal M ξ z z⟫_ℂ).re :=
    inner_re_symm (𝕜 := ℂ) (offDiagonal M ξ z z) ξ
  simp only [dual, inner_pair, inner_neg_right, ← Complex.coe_smul, inner_smul_right,
    Complex.add_re, Complex.neg_re, Complex.re_ofReal_mul,
    ContinuousLinearMap.adjoint_inner_right, he'] at he
  exact sub_eq_zero.mp ((sub_eq_add_neg _ _).trans he)

/-- The common perpendicular of the two weighted trial spaces is
orthogonal to all sources of the form `(A ξ, 0)`. -/
theorem common_perp (ht : 0 < t) (hp : 0 < p) (hu : 0 < u)
    {A : H →L[ℂ] H} (hA : A ∈ M) (w : Pair ι H)
    (h : ∀ X : ↥M, (⟪w, direct ξ η t p X.val⟫_ℂ).re = 0)
    (k : ∀ B : ↥(intertwiners ι M), (⟪w, dual ξ η u p B.val⟫_ℂ).re = 0) :
    (⟪w, pair (A ξ) (0 : Space ι H)⟫_ℂ).re = 0 := by
  let y := w.fst
  let z := w.snd
  let S := (relation M ξ z).topologicalClosure
  have hn := direct_perp (M := M) (y := y) (z := z) h
  have hd := dual_perp (M := M) (y := y) (z := z) k
  have hm := block_negative hn
  have hb : (⟪y, offDiagonal M ξ z η⟫_ℂ).re ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (Real.sqrt_pos.mpr (mul_pos ht hp))
    exact (le_add_of_nonneg_left (mul_nonneg ht.le (sq_nonneg _))).trans_eq hm
  have hz : Sᗮ.starProjection (pair ξ 0) = 0 := by
    have hl := (hd.symm.le.trans (mul_nonpos_of_nonneg_of_nonpos hu.le hb))
    have he := nonpos_of_mul_nonpos_right hl (Real.sqrt_pos.mpr (mul_pos hu hp))
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _)))
  have hm' : pair ξ (0 : Space ι H) ∈ S := by
    rw [Submodule.starProjection_orthogonal, sub_apply, ContinuousLinearMap.id_apply,
      sub_eq_zero] at hz
    exact Submodule.starProjection_eq_self_iff.mp hz.symm
  have he := (Submodule.mem_orthogonal' S _).mp hn _ (simultaneous_mem hA hm')
  rw [simultaneous_pair, map_zero, inner_pair, inner_zero_right, add_zero,
    ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal] at he
  have hz' : ⟪y, A ξ⟫_ℂ = 0 :=
    (mul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr ht.ne')
  change (⟪pair y z, pair (A ξ) (0 : Space ι H)⟫_ℂ).re = 0
  rw [inner_pair, hz', inner_zero_right, zero_add, Complex.zero_re]

end UniqueCFT.Entropy.PulseWord.Algebra.Purification
end
