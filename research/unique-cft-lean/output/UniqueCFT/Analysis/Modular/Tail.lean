module

public import UniqueCFT.Analysis.Modular.Calculus

/-! Sharp one-sided modular tails from the Tomita graph. The norm estimate
uses the two bounded blocks of the graph projection and continuous
functions only. It does not require a spectral measure for an unbounded
operator or an identification of its whole domain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open ClosedSubmodule
open scoped InnerProductSpace Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : StandardSubspace E)

/-- The cutoff factors through the right-hand side of the graph equation. -/
theorem minus_factor (n : ℕ) :
    minus S n = cfc (factor n) (transform S) * (1 - transform S) := by
  have he : 1 - transform S = cfc (fun s : ℝ => 1 - s) (transform S) := by
    rw [← cfc_one ℝ _ (transform_selfAdjoint S)]
    conv_lhs => rhs; rw [← cfc_id ℝ _ (transform_selfAdjoint S)]
    rw [← cfc_sub _ _ _ (by fun_prop) (by fun_prop)]
    rfl
  rw [he, ← cfc_mul _ _ _ (factor_continuous _).continuousOn (by fun_prop)]
  exact cfc_congr fun s _ => (factor_mul n s).symm

private theorem square_factor (n : ℕ) :
    ‖cfc (factor n) (transform S) * (transform S - transform S * transform S) *
      cfc (factor n) (transform S)‖ ≤ decay n ^ 2 := by
  have he : transform S - transform S * transform S =
      cfc (fun s : ℝ => s - s * s) (transform S) := by
    conv_lhs => rw [← cfc_id ℝ _ (transform_selfAdjoint S)]
    rw [← cfc_mul _ _ _ (by fun_prop) (by fun_prop), ← cfc_sub _ _ _ (by fun_prop) (by fun_prop)]
    rfl
  rw [he, ← cfc_mul _ _ _ (factor_continuous _).continuousOn (by fun_prop),
    ← cfc_mul _ _ _ (by fun_prop) (factor_continuous _).continuousOn]
  apply norm_cfc_le (sq_nonneg _)
  intro s hs
  have hu := spectrum_transform S hs
  have hpos : 0 ≤ factor n s * (s - s * s) * factor n s := by
    rw [mul_right_comm]
    exact mul_nonneg (mul_self_nonneg _) (sub_nonneg.mpr (mul_le_of_le_one_right hu.1 hu.2))
  rw [Real.norm_of_nonneg hpos]
  exact factor_bound n s

theorem flip_factor_bound (n : ℕ) (x : E) :
    ‖flip S (cfc (factor n) (transform S) x)‖ ≤ decay n * ‖x‖ := by
  have hb := ContinuousLinearMap.le_of_opNorm_le _ (square_factor S n) x
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (decay_pos n).le (norm_nonneg _)),
    ← real_inner_self_eq_norm_sq, ← flip_symm, flip_flip, ← cfc_real_symm]
  simp only [mul_apply_eq_comp, sub_apply] at hb
  exact (real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right hb (norm_nonneg x)).trans_eq (by ring))

variable {S} {x y : E}

/-- On the Tomita graph, negative modular frequencies of x are controlled
by the norm of its conjugate y. -/
theorem Graph.minus_bound (h : Graph S x y) (n : ℕ) :
    ‖minus S n x‖ ≤ ‖y‖ * Real.exp (-(π * (16 : ℝ)^n)) := by
  change ‖minus S n x‖ ≤ ‖y‖ * decay n
  by_cases hx : minus S n x = 0
  · rw [hx, norm_zero]
    exact mul_nonneg (norm_nonneg _) (decay_pos n).le
  apply (mul_le_mul_iff_of_pos_right (norm_pos_iff.mpr hx)).mp
  rw [← sq, ← real_inner_self_eq_norm_sq]
  have he : minus S n x = cfc (factor n) (transform S) (flip S y) := by
    rw [minus_factor, mul_apply_eq_comp, sub_apply, one_apply_eq_self, h.equation]
  conv_lhs => lhs; rw [he]
  rw [cfc_real_symm, flip_symm, mul_assoc]
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (flip_factor_bound S n _) (norm_nonneg _))

/-- The symplectic complement has the opposite high-frequency tail. -/
theorem Graph.plus_bound (h : Graph S.symplComp x y) (n : ℕ) :
    ‖plus S n x‖ ≤ ‖y‖ * Real.exp (-(π * (16 : ℝ)^n)) := h.minus_bound n

end UniqueCFT.Modular
end
