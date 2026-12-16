module

public import UniqueCFT.Analysis.Modular.Algebra
public import UniqueCFT.Analysis.Modular.Positive
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! Clipping a self-adjoint bounded operator cannot increase the error
against a commuting self-adjoint operator already inside the prescribed
bounds. The argument uses only one-variable continuous calculus. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {A B : E →L[ℂ] E} {R : ℝ}

theorem cfc_mem {A : E →L[ℂ] E} (hA : A ∈ M) (f : ℝ → ℝ) : cfc f A ∈ M := by
  rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro Y hY
  have h : Commute Y A := (VonNeumannAlgebra.mem_commutant_iff.mp hY _ hA).symm
  exact (h.symm.cfc_real f).symm.eq

/-- Symmetric scalar truncation. -/
def truncate (R s : ℝ) := max (-R) (min s R)

private def over (R s : ℝ) := max 0 (s - R)
private def under (R s : ℝ) := max 0 (-R - s)

@[fun_prop] theorem truncate_continuous (R : ℝ) : Continuous (truncate R) := by
  unfold truncate
  fun_prop

private theorem over_cont (R : ℝ) : Continuous (over R) := by unfold over; fun_prop
private theorem under_cont (R : ℝ) : Continuous (under R) := by unfold under; fun_prop

theorem truncate_norm (hR : 0 ≤ R) (A : E →L[ℂ] E) : ‖cfc (truncate R) A‖ ≤ R := by
  apply norm_cfc_le hR
  intro s _
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (neg_le_self hR) (min_le_right _ _)⟩

private theorem error_decomp (ha : IsSelfAdjoint A) (hR : 0 ≤ R) :
    A - cfc (truncate R) A = cfc (over R) A - cfc (under R) A := by
  conv_lhs => lhs; rw [← cfc_id ℝ A ha]
  rw [← cfc_sub _ _ _ (by fun_prop) (truncate_continuous _).continuousOn,
    ← cfc_sub _ _ _ (over_cont _).continuousOn (under_cont _).continuousOn]
  apply cfc_congr
  intro s _
  simp only [id_eq, over, under, truncate]
  rcases le_total s (-R) with h | h
  · rw [min_eq_left (by linarith), max_eq_left h, max_eq_left (by linarith),
      max_eq_right (by linarith)]
    ring
  · rcases le_total R s with he | he
    · rw [min_eq_right he, max_eq_right (by linarith), max_eq_right (by linarith),
        max_eq_left (by linarith)]
      ring
    · rw [min_eq_left he, max_eq_right h, max_eq_left (by linarith),
        max_eq_left (by linarith), sub_self, sub_self]

private theorem outer_products (ha : IsSelfAdjoint A) (hR : 0 ≤ R) :
    cfc (over R) A * cfc (truncate R) A = cfc (over R) A * algebraMap ℝ _ R ∧
    cfc (under R) A * cfc (truncate R) A = -(cfc (under R) A * algebraMap ℝ _ R) := by
  rw [← cfc_const R A ha]
  constructor
  · rw [← cfc_mul _ _ _ (over_cont _).continuousOn (truncate_continuous _).continuousOn,
      ← cfc_mul _ _ _ (over_cont _).continuousOn (by fun_prop)]
    apply cfc_congr
    intro s _
    rcases le_total s R with h | h
    · simp only [over, max_eq_left (sub_nonpos.mpr h), zero_mul]
    · dsimp only
      rw [truncate, min_eq_right h, max_eq_right (neg_le_self hR)]
  · rw [← cfc_mul _ _ _ (under_cont _).continuousOn (truncate_continuous _).continuousOn,
      ← cfc_mul _ _ _ (under_cont _).continuousOn (by fun_prop), ← cfc_neg]
    apply cfc_congr
    intro s _
    rcases le_total s (-R) with h | h
    · dsimp only
      rw [truncate, min_eq_left (by linarith), max_eq_left h, mul_neg]
    · simp only [under, max_eq_left (sub_nonpos.mpr h), zero_mul, neg_zero]

private theorem error_positive (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (hc : Commute A B) :
    0 ≤ (A - cfc (truncate ‖B‖) A) * (cfc (truncate ‖B‖) A - B) := by
  let N := algebraMap ℝ (E →L[ℂ] E) ‖B‖
  have h₁ : 0 ≤ N - B := sub_nonneg.mpr (IsSelfAdjoint.le_algebraMap_norm_self B hb)
  have h₂ : 0 ≤ N + B := by
    have h := IsSelfAdjoint.le_algebraMap_norm_self (-B) hb.neg
    rw [norm_neg] at h
    exact neg_le_iff_add_nonneg.mp h
  have hp : 0 ≤ cfc (over ‖B‖) A := cfc_nonneg fun s _ => le_max_left _ _
  have hn : 0 ≤ cfc (under ‖B‖) A := cfc_nonneg fun s _ => le_max_left _ _
  have hc₁ : Commute (cfc (over ‖B‖) A) (N - B) :=
    (Algebra.commute_algebraMap_right _ _).sub_right (hc.cfc_real _)
  have hc₂ : Commute (cfc (under ‖B‖) A) (N + B) :=
    (Algebra.commute_algebraMap_right _ _).add_right (hc.cfc_real _)
  obtain ⟨ho, hu⟩ := outer_products ha (norm_nonneg B)
  rw [error_decomp ha (norm_nonneg B), sub_mul, mul_sub, mul_sub, ho, hu]
  refine (add_nonneg (hc₁.mul_nonneg hp h₁) (hc₂.mul_nonneg hn h₂)).trans_eq ?_
  unfold N
  rw [mul_sub, mul_add]
  abel

/-- Clipping is a contraction relative to a commuting self-adjoint target
on every vector, without any common spectral measure. -/
theorem truncate_error (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hc : Commute A B) (x : E) :
    ‖cfc (truncate ‖B‖) A x - B x‖ ≤ ‖A x - B x‖ := by
  let T := cfc (truncate ‖B‖) A
  have ht : IsSelfAdjoint T := (cfc_star _ _).symm
  have hp := (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (error_positive ha hb hc)).re_inner_nonneg_left x
  change 0 ≤ (⟪((A - T) * (T - B)) x, x⟫_ℂ).re at hp
  rw [mul_apply_eq_comp, (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (ha.sub ht)).apply_clm, sub_apply, sub_apply] at hp
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    show A x - B x = (T x - B x) + (A x - T x) by abel, norm_add_sq (𝕜 := ℂ)]
  change ‖T x - B x‖ ^ 2 ≤ _
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (mul_nonneg (by norm_num) hp))
    (sq_nonneg _)

end UniqueCFT.Modular
end
