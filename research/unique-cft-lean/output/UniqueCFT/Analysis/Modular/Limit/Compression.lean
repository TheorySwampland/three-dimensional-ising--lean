module

public import UniqueCFT.Analysis.Modular.Positive

/-!
# A bounded transform on the full Hilbert space

This operator also makes sense when the real subspace is not standard.
It is zero on the orthogonal complement of the complex cyclic space.
The finite matrix approximants need not be cyclic on the ambient space.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex ClosedSubmodule
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (K : ClosedSubmodule ℝ E)

def projectionAverage : E →L[ℝ] E := (1/2 : ℝ) • (proj K + proj K.mulI)

theorem average_I (x : E) : projectionAverage K (I • x) = I • projectionAverage K x := by
  simp only [projectionAverage, smul_apply, add_apply, proj_I, mulI_mulI_eq]
  rw [add_comm, ← smul_add, smul_comm]

def compression : E →L[ℂ] E where
  toFun := projectionAverage K
  map_add' := map_add _
  map_smul' z x := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul, map_add, map_smul, map_smul,
      average_I, ← Complex.coe_smul, ← Complex.coe_smul, ← mul_smul, ← add_smul,
      Complex.re_add_im]
    rfl
  cont := (projectionAverage K).continuous

theorem compression_apply (x : E) : compression K x =
    (1/2 : ℝ) • (proj K x + proj K.mulI x) := rfl

theorem compression_standard (S : StandardSubspace E) :
    compression S.toClosedSubmodule = transform S := rfl

theorem compression_selfAdjoint : IsSelfAdjoint (compression K) := by
  have hs (x y : E) : ⟪compression K x, y⟫_ℝ = ⟪x, compression K y⟫_ℝ := by
    simp only [compression_apply, real_inner_smul_left, real_inner_smul_right,
      inner_add_left, inner_add_right, proj_symm]
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  apply Complex.ext
  · exact hs x y
  · have h := hs x (I • y)
    simp only [inner_real_eq_re_inner, map_smul, inner_smul_right, Complex.I_mul_re, neg_inj] at h
    exact h

theorem compression_norm : ‖compression K‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [compression_apply, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ)), one_mul]
  have h (L : ClosedSubmodule ℝ E) : ‖proj L x‖ ≤ ‖x‖ :=
    Submodule.norm_starProjection_apply_le _ _
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
    (by linarith [h K, h K.mulI])

theorem spectrum_compression :
    spectrum ℝ (compression K) ⊆ Set.Icc (-1 : ℝ) 1 := by
  intro t ht
  have hh := (spectrum.norm_le_norm_of_mem ht).trans (compression_norm K)
  rw [Real.norm_eq_abs] at hh
  exact abs_le.mp hh

end UniqueCFT.Modular
end
