module

public import UniqueCFT.Entropy.Purification.Relation

/-! The two signs of the off-diagonal block. A pair in the orbit
gives a positive form. A pair in the orthogonal complement gives a
negative form. Both identities retain the full squared error. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Purification

open Amplification
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [Fintype ι]

omit [InnerProductSpace ℂ H] [Fintype ι] in
private theorem pair_add (x : H) (z : Space ι H) :
    pair x z = pair x (0 : Space ι H) + pair (0 : H) z := by
  apply WithLp.ofLp_injective 2
  change (x, z) = (x + 0, 0 + z)
  rw [add_zero, zero_add]

omit [Fintype ι] in
private theorem pair_scale (x : H) (z : Space ι H) (a b : ℝ) :
    pair (a • x) (b • z) =
      (a : ℂ) • pair x (0 : Space ι H) + (b : ℂ) • pair (0 : H) z := by
  apply WithLp.ofLp_injective 2
  change (a • x, b • z) =
    ((a : ℂ) • x + (b : ℂ) • (0 : H), (a : ℂ) • (0 : Space ι H) + (b : ℂ) • z)
  rw [smul_zero, smul_zero, zero_add, add_zero, Complex.coe_smul, Complex.coe_smul]

private theorem re_projection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : Submodule ℂ E) [S.HasOrthogonalProjection] (u : E) :
    (⟪u, S.starProjection u⟫_ℂ).re = ‖S.starProjection u‖ ^ 2 := by
  rw [← S.inner_starProjection_left_eq_right]
  exact S.re_inner_starProjection_eq_normSq u

variable [CompleteSpace H] {M : VonNeumannAlgebra H} {ξ y : H} {z η : Space ι H} {a b : ℝ}

private theorem block_entry (M : VonNeumannAlgebra H) (ξ y : H) (z η : Space ι H) :
    ⟪pair y (0 : Space ι H),
      (relation M ξ z).topologicalClosure.starProjection (pair 0 η)⟫_ℂ =
      ⟪y, offDiagonal M ξ z η⟫_ℂ := by
  rw [WithLp.prod_inner_apply]
  change ⟪y, offDiagonal M ξ z η⟫_ℂ + ⟪(0 : Space ι H), _⟫_ℂ = _
  rw [inner_zero_left, add_zero]

/-- The block evaluated on an orthogonal pair has nonpositive real part. -/
theorem block_negative (hn : pair (a • y) (b • η) ∈ (relation M ξ z).topologicalClosureᗮ) :
    a * ‖(relation M ξ z).topologicalClosure.starProjection (pair y 0)‖ ^ 2 +
      b * (⟪y, offDiagonal M ξ z η⟫_ℂ).re = 0 := by
  let S := (relation M ξ z).topologicalClosure
  have h := S.starProjection_apply_eq_zero_iff.mpr hn
  rw [pair_scale y η, map_add, map_smul, map_smul] at h
  have he := congrArg (fun w => (⟪pair y (0 : Space ι H), w⟫_ℂ).re) h
  simp only [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul,
    inner_zero_right, Complex.zero_re, S, re_projection, block_entry] at he
  exact he

/-- The block evaluated on the generating pair gives exactly the
squared distance of the first coordinate to the orbit. -/
theorem block_positive (M : VonNeumannAlgebra H) (ξ : H) (z : Space ι H) :
    (⟪ξ, offDiagonal M ξ z z⟫_ℂ).re =
      ‖(relation M ξ z).topologicalClosureᗮ.starProjection (pair ξ 0)‖ ^ 2 := by
  let S := (relation M ξ z).topologicalClosure
  let u : Pair ι H := pair ξ 0
  have h : S.starProjection (pair ξ z) = pair ξ z :=
    Submodule.starProjection_eq_self_iff.mpr (pair_mem M ξ z)
  rw [pair_add ξ z, map_add] at h
  have he := congrArg (fun w => (⟪u,w⟫_ℂ).re) h
  simp only [inner_add_right, Complex.add_re, u, S, re_projection, block_entry] at he
  have hzero : ⟪u, pair 0 z⟫_ℂ = 0 := by
    rw [show u = pair ξ (0 : Space ι H) from rfl, inner_pair, inner_zero_right,
      inner_zero_left, add_zero]
  have huu : (⟪u,u⟫_ℂ).re = ‖u‖^2 := by
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖u‖ : ℂ) ^ 2).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  change ‖S.starProjection u‖ ^ 2 + (⟪ξ, offDiagonal M ξ z z⟫_ℂ).re =
    (⟪u,u⟫_ℂ).re + (⟪u,pair 0 z⟫_ℂ).re at he
  rw [hzero, Complex.zero_re, add_zero, huu,
    Submodule.norm_sq_eq_add_norm_sq_starProjection u S] at he
  exact add_left_cancel he

end UniqueCFT.Entropy.PulseWord.Algebra.Purification
end
