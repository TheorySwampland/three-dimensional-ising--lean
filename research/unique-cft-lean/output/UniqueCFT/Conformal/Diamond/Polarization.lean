module

public import UniqueCFT.Conformal.Diamond.Cap
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.LinearCombination

/-! Polarization on a fixed dense complex domain. Each operator is
linear on that domain and has a real diagonal. The difference of two
generators is never asserted to be a closed operator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The real vector space of operators with a real diagonal on the
selected domain. No topology on this space is used. -/
def symmetricPart (D : Submodule ℂ E) : Submodule ℝ (D →ₗ[ℂ] E) where
  carrier := {A | ∀ ξ : D, (⟪ξ.val, A ξ⟫_ℂ).im = 0}
  zero_mem' := by intro ξ; simp
  add_mem' := by
    intro A B ha hb ξ
    simp only [LinearMap.add_apply, inner_add_right, Complex.add_im, ha ξ, hb ξ, zero_add]
  smul_mem' := by
    intro t A ha ξ
    simp only [LinearMap.smul_apply, inner_smul_right_eq_smul, Complex.real_smul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, ha ξ, mul_zero, zero_mul, add_zero]

variable {D : Submodule ℂ E}

/-- A diagonal scalar probe. -/
def expectation (ξ : D) : symmetricPart D →ₗ[ℝ] ℝ where
  toFun A := (⟪ξ.val, A.val ξ⟫_ℂ).re
  map_add' A B := by simp [inner_add_right]
  map_smul' t A := by simp [inner_smul_right_eq_smul]

/-- Evaluate a skew generator on a single common-domain vector. -/
def skewValue (ξ : D) : symmetricPart D →ₗ[ℝ] E where
  toFun A := Complex.I • (A.val ξ)
  map_add' A B := by simp [smul_add]
  map_smul' t A := by simp [smul_comm Complex.I t]

private theorem off_diagonal_of_zero (A : D →ₗ[ℂ] E)
    (h : ∀ ξ : D, ⟪ξ.val, A ξ⟫_ℂ = 0) (η ξ : D) : ⟪η.val, A ξ⟫_ℂ = 0 := by
  have h₁ := h (η + ξ)
  have h₂ := h (η + Complex.I • ξ)
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, map_add, map_smul,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_I,
    h η, h ξ, mul_zero, zero_add, add_zero] at h₁ h₂
  have ho := mul_eq_zero.mp (show (2 * Complex.I) * ⟪η.val, A ξ⟫_ℂ = 0 by
    linear_combination Complex.I * h₁ + h₂)
  exact ho.resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)

/-- All real expectations on the common domain separate its operators.
Density is used only after the two algebraic polarizations. -/
theorem separates_expectation (hd : Dense (D : Set E)) :
    Separates (expectation (D := D)) := by
  intro A B he
  have hz (ξ : D) : ⟪ξ.val, (A.val - B.val) ξ⟫_ℂ = 0 := by
    apply Complex.ext
    · rw [LinearMap.sub_apply, inner_sub_right, Complex.sub_re, Complex.zero_re, sub_eq_zero]
      exact he ξ
    · rw [LinearMap.sub_apply, inner_sub_right, Complex.sub_im, A.property ξ, B.property ξ,
        sub_zero, Complex.zero_im]
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply LinearMap.ext
  intro ξ
  let x := (A.val - B.val) ξ
  have hv : ∀ y : E, ⟪y, x⟫_ℂ = 0 := by
    intro y
    have hc : IsClosed {z : E | ⟪z, x⟫_ℂ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    exact hc.closure_subset_iff.mpr (fun z hz' => off_diagonal_of_zero _ hz ⟨z, hz'⟩ ξ) (hd y)
  exact inner_self_eq_zero.mp (hv x)

end UniqueCFT.Diamond
end
