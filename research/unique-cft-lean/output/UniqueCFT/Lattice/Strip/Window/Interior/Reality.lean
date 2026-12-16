module

public import UniqueCFT.Entropy.WordVector
import Mathlib.Tactic.Linarith

/-! Real coordinates for operators on the complexification of a real
Hilbert space. The real part commutes with adjoints and is contractive
on each vector, even when the approximating operators have no common
norm bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open ContinuousLinearMap
open scoped RealInnerProductSpace ComplexConjugate

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure RealForm (E H : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  lift : E →L[ℝ] H
  proj : H →L[ℝ] E
  pairing : ∀ v w, inner ℂ (lift v) (lift w) = (⟪v,w⟫ : ℂ)
  retract : ∀ v, proj (lift v) = v
  orthogonal : ∀ v, proj (Complex.I • lift v) = 0
  total : ∀ z, ∃ v w, z = lift v + Complex.I • lift w

namespace RealForm

variable (F : RealForm E H)

theorem norm_lift (v : E) : ‖F.lift v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← real_inner_self_eq_norm_sq, F.pairing]
  rfl

theorem proj_pair (v : E) (z : H) : ⟪v,F.proj z⟫ = (inner ℂ (F.lift v) z).re := by
  obtain ⟨x,y,rfl⟩ := F.total z
  simp only [map_add, F.retract, F.orthogonal, add_zero, inner_add_right, inner_smul_right,
    F.pairing, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im,
    neg_zero]

theorem norm_proj (z : H) : ‖F.proj z‖ ≤ ‖z‖ := by
  rcases (norm_nonneg (F.proj z)).eq_or_lt with h|h
  · exact h.symm.trans_le (norm_nonneg _)
  apply le_of_mul_le_mul_left _ h
  rw [← pow_two, ← real_inner_self_eq_norm_sq, F.proj_pair]
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq (by rw [F.norm_lift]))

theorem dist_proj (z w : H) : dist (F.proj z) (F.proj w) ≤ dist z w := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact F.norm_proj _

theorem proj_smul_lift (c : ℂ) (v : E) : F.proj (c • F.lift v) = c.re • v := by
  apply ext_inner_left ℝ
  intro w
  rw [F.proj_pair, inner_smul_right, F.pairing, real_inner_smul_right]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem split (z : H) :
    z = F.lift (F.proj z) + Complex.I • F.lift (F.proj (-Complex.I • z)) := by
  obtain ⟨x,y,rfl⟩ := F.total z
  simp only [map_add, F.retract, F.orthogonal, add_zero, smul_add, smul_smul, neg_mul,
    Complex.I_mul_I, neg_neg, one_smul, neg_smul, map_neg, neg_zero, zero_add]

def re (A : H →L[ℂ] H) : E →L[ℝ] E :=
  F.proj.comp ((A.restrictScalars ℝ).comp F.lift)

def im (A : H →L[ℂ] H) : E →L[ℝ] E := F.re (-Complex.I • A)

theorem re_apply (A : H →L[ℂ] H) (v : E) :
    F.re A v = F.proj (A (F.lift v)) := rfl

theorem act (A : H →L[ℂ] H) (v : E) :
    A (F.lift v) = F.lift (F.re A v) + Complex.I • F.lift (F.im A v) :=
  F.split _

theorem re_mul (A B : H →L[ℂ] H) :
    F.re (A * B) = F.re A * F.re B + F.re (Complex.I • A) * F.im B := by
  ext v
  change F.proj (A (B (F.lift v))) = _
  rw [F.act B v, map_add, map_smul, map_add]
  rfl

variable [CompleteSpace E] [CompleteSpace H]

theorem re_star (A : H →L[ℂ] H) : F.re (star A) = adjoint (F.re A) := by
  ext v
  apply ext_inner_left ℝ
  intro w
  rw [F.re_apply, F.proj_pair, star_eq_adjoint, adjoint_inner_right, adjoint_inner_right,
    real_inner_comm, F.re_apply, F.proj_pair, ← inner_conj_symm (F.lift v), Complex.conj_re]

theorem im_star (A : H →L[ℂ] H) : F.im (star A) = -adjoint (F.im A) := by
  have h : -Complex.I • star A = -star (-Complex.I • A) := by
    rw [star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg, neg_smul]
  unfold im
  rw [h, ← F.re_star]
  ext v
  change F.proj (-_) = -F.proj _
  rw [map_neg]
  rfl

theorem act_star (A : H →L[ℂ] H) (v : E) :
    star A (F.lift v) =
      F.lift (adjoint (F.re A) v) + conj Complex.I • F.lift (adjoint (F.im A) v) := by
  rw [F.act, F.re_star, F.im_star, neg_apply, map_neg, smul_neg, Complex.conj_I, neg_smul]

end RealForm
end UniqueCFT.StripWindow.Interior
end
