module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-! Finite orthonormal estimates imply compactness. A non-negligible
orthogonal remainder would allow another unit vector of large image.
The common square-sum bound stops this extension after finitely many
steps and gives an operator-norm approximation of finite rank. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.CompactBound

open Set Submodule
open scoped RealInnerProductSpace

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : H →L[ℝ] E} {C ε : ℝ}

private theorem large_frame
    (h : ∀ V : Submodule ℝ H, FiniteDimensional ℝ V →
      ∃ x ∈ Vᗮ, ε * ‖x‖ < ‖A x‖) (n : ℕ) :
    ∃ u : Fin n → H, Orthonormal ℝ u ∧ ∀ i, ε < ‖A (u i)‖ := by
  induction n with
  | zero => exact ⟨fun _ => 0,Orthonormal.of_isEmpty _,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := ih
    let V := span ℝ (range u)
    obtain ⟨x,hx,ha⟩ := h V (FiniteDimensional.span_of_finite ℝ (finite_range u))
    have hx₀ : x ≠ 0 := by rintro rfl; simp at ha
    let y := ‖x‖⁻¹ • x
    have hy : y ∈ Vᗮ := Vᗮ.smul_mem _ hx
    refine ⟨Matrix.vecCons y u,orthonormal_vecCons_iff.mpr ⟨?_,?_,hu⟩,?_⟩
    · rw [show y = ‖x‖⁻¹ • x from rfl,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx₀)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
    · exact fun i => (mem_orthogonal' _ _).mp hy _ (subset_span (mem_range_self i))
    rw [Fin.forall_fin_succ]
    refine ⟨?_,he⟩
    change ε < ‖A (‖x‖⁻¹ • x)‖
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx₀)),
      lt_inv_mul_iff₀ (norm_pos_iff.mpr hx₀),mul_comm]
    exact ha

theorem small_complement
    (h : ∀ {n : ℕ} {u : Fin n → H}, Orthonormal ℝ u → ∑ i, ‖A (u i)‖^2 ≤ C)
    (hε : 0 < ε) :
    ∃ V : Submodule ℝ H, FiniteDimensional ℝ V ∧ ∀ x ∈ Vᗮ, ‖A x‖ ≤ ε * ‖x‖ := by
  by_contra! hn
  obtain ⟨n,hn'⟩ := exists_nat_gt (C / ε^2)
  obtain ⟨u,hu,he⟩ := large_frame hn n
  have hi : ∑ _ : Fin n, ε^2 ≤ ∑ i, ‖A (u i)‖^2 :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ hε.le (he i).le _
  rw [Fin.sum_const,nsmul_eq_mul] at hi
  exact ((div_lt_iff₀ (sq_pos_of_pos hε)).mp hn').not_ge (hi.trans (h hu))

theorem compact_of_frame [CompleteSpace E]
    (h : ∀ {n : ℕ} {u : Fin n → H}, Orthonormal ℝ u → ∑ i, ‖A (u i)‖^2 ≤ C) :
    IsCompactOperator A := by
  have hc : IsClosed {T : H →L[ℝ] E | IsCompactOperator T} :=
    isClosed_setOfPred_isCompactOperator
  apply hc.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨V,hV,hs⟩ := small_complement h (half_pos hε)
  let B := (A.comp V.subtypeL).comp V.orthogonalProjectionOnto
  refine ⟨B,(isCompactOperator_of_locallyCompactSpace_rng (A.comp V.subtypeL)).comp_clm
    V.orthogonalProjectionOnto,?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (A-B).opNorm_le_bound (half_pos hε).le
  intro x
  change ‖A x - A (V.starProjection x)‖ ≤ _
  rw [← map_sub]
  refine (hs _ (sub_starProjection_mem_orthogonal x)).trans
    (mul_le_mul_of_nonneg_left ?_ (half_pos hε).le)
  rw [← starProjection_orthogonal_val]
  exact norm_starProjection_apply_le _ _

end UniqueCFT.CompactBound
end
