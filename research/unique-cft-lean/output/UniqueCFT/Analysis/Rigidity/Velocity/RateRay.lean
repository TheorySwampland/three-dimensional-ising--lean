module

public import UniqueCFT.Analysis.Rigidity.Velocity.RateBlend
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! A slowly varying rate in logarithmic radius yields a radial
map whose error on any chord is at most the Lipschitz constant of
the rate times the chord length. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Blend

open Set
open scoped RealInnerProductSpace

variable {u : ℝ → ℝ} {C L : ℝ}

theorem log_drop (h : Blend u C L) (hL : 0 ≤ L) {r s : ℝ} (hr : 0 ≤ r) (hs : r ≤ s) :
    |u (Real.log r)-u (Real.log s)| * r ≤ L*(s-r) := by
  rcases hr.eq_or_lt with he|he
  · rw [← he,mul_zero,sub_zero]
    exact mul_nonneg hL (hr.trans hs)
  have hl := Real.log_le_log he hs
  rw [abs_of_nonneg (sub_nonneg.mpr (h.anti hl))]
  refine (mul_le_mul_of_nonneg_right (h.drop _ _ hl) hr).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hL
  have hu := Real.log_le_sub_one_of_pos (div_pos (he.trans_le hs) he)
  rw [Real.log_div (he.trans_le hs).ne' he.ne'] at hu
  have hh := mul_le_mul_of_nonneg_right hu hr
  rwa [sub_mul (s / r),div_mul_cancel₀ _ he.ne',one_mul] at hh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def ray (u : ℝ → ℝ) (x : E) : E := u (Real.log ‖x‖) • x

private theorem ordered (h : Blend u C L) (hL : 0 ≤ L) {x y : E} (he : ‖x‖ ≤ ‖y‖) :
    ‖(ray u y-ray u x)-u (Real.log ‖y‖) • (y-x)‖ ≤ L*‖y-x‖ := by
  rw [ray,ray,show ∀ a b : ℝ, a • y-b • x-a • (y-x) = (a-b) • x from
    fun a b => by module,norm_smul,Real.norm_eq_abs,abs_sub_comm]
  exact (h.log_drop hL (norm_nonneg _) he).trans
    (mul_le_mul_of_nonneg_left (norm_sub_norm_le y x) hL)

theorem chord (h : Blend u C L) (hL : 0 ≤ L) (x y : E) :
    ∃ k ∈ Icc (1:ℝ) C, ‖(ray u y-ray u x)-k • (y-x)‖ ≤ L*‖y-x‖ := by
  rcases le_total ‖x‖ ‖y‖ with he|he
  · exact ⟨_,h.bounds _,h.ordered hL he⟩
  refine ⟨_,h.bounds (Real.log ‖x‖),?_⟩
  rw [show ray u y-ray u x-u (Real.log ‖x‖) • (y-x) =
    -(ray u x-ray u y-u (Real.log ‖x‖) • (x-y)) by module,norm_neg,norm_sub_rev y x]
  exact h.ordered hL he

theorem ray_lip (h : Blend u C L) (hL : 0 ≤ L) (x y : E) :
    ‖ray u y-ray u x‖ ≤ (C+L)*‖y-x‖ := by
  obtain ⟨k,hk,he⟩ := h.chord hL x y
  have hv := norm_sub_norm_le (ray u y-ray u x) (k • (y-x))
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hk.1)] at hv
  linarith only [he,hv,mul_le_mul_of_nonneg_right hk.2 (norm_nonneg (y-x))]

theorem ray_mono (h : Blend u C L) (hL : 0 ≤ L) (x y : E) :
    (1-L)*‖y-x‖^2 ≤ ⟪y-x,ray u y-ray u x⟫ := by
  obtain ⟨k,hk,he⟩ := h.chord hL x y
  have hi := (abs_real_inner_le_norm (y-x) _).trans
    (mul_le_mul_of_nonneg_left he (norm_nonneg (y-x)))
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at hi
  linarith only [(abs_le.mp hi).1,mul_le_mul_of_nonneg_right hk.1 (sq_nonneg ‖y-x‖)]

end UniqueCFT.Rigidity.Velocity.Blend
end
