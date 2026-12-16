module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitProjectionCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Above a common logarithmic threshold the original edge
contributes nonnegative work. Only concentration of negative
projections remains after the positive debit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Real
open scoped RealInnerProductSpace

variable {J : Type*} [Fintype J] {x y z : ℝ}

theorem projected_clip (hg : |x| ≤ y) (hz : 0 ≤ z) (a : ℝ) :
    x * max a 0 - z - max (-x) 0 * max (log (y/z)) 0 ≤
      x * max (log (y/z) + a) 0 := by
  rcases le_total 0 x with h|h
  · rw [max_eq_right (neg_nonpos.mpr h),zero_mul,sub_zero]
    rcases le_total 0 a with ha|ha
    · rw [max_eq_left ha]
      have hh := log_debit h ((le_abs_self x).trans hg) hz
      have ht := mul_le_mul_of_nonneg_left (le_max_left (log (y/z)+a) 0) h
      linarith only [hh,ht]
    rw [max_eq_right ha,mul_zero]
    exact (sub_nonpos.mpr hz).trans (mul_nonneg h (le_max_right _ _))
  rw [max_eq_left (neg_nonneg.mpr h),neg_mul,sub_neg_eq_add]
  have hm : max (log (y/z)+a) 0 ≤ max (log (y/z)) 0 + max a 0 :=
    max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  linarith only [mul_le_mul_of_nonpos_left hm h,hz]

variable {g f c : J → ℝ} {D : ℝ}

theorem projection_clip (hg : ∀ j, |g j| ≤ f j) (hc : ∀ j, 0 ≤ c j)
    (hs : ∑ j, c j = 1) (hw : 0 ≤ ∑ j, g j)
    (hD : 0 ≤ D) (a : ℝ) :
    -D - (∑ j, f j) - log_loss g (fun j => max (-g j) 0) c D ≤
      ∑ j, g j * max (log (f j/(c j*D)) + a) 0 := by
  have h₁ : log_loss g f c D ≤ (∑ j, f j) + log_loss g (fun j => max (-g j) 0) c D := by
    unfold log_loss
    rw [←sum_add_distrib]
    exact sum_le_sum fun j _ => log_loss_change (le_max_right _ _)
      (max_le ((neg_le_abs _).trans (hg j)) ((abs_nonneg _).trans (hg j)))
      (mul_nonneg (hc j) hD)
  have h := sum_le_sum (s := univ) fun j _ => projected_clip (hg j) (mul_nonneg (hc j) hD) a
  rw [sum_sub_distrib,sum_sub_distrib,←sum_mul,←sum_mul,hs,one_mul] at h
  change _ - D - log_loss g f c D ≤ _ at h
  linarith only [h,h₁,mul_nonneg hw (le_max_right a 0)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M R l : ℝ} {d : E} {q : J → E}

theorem projection_high (hq : ∑ j, q j = l • d) (hl : 0 ≤ l)
    (hc : ∀ j, 0 ≤ c j) (hs : ∑ j, c j = 1)
    (hz : ∀ j, c j = 0 → ‖d‖ * ‖q j‖ = 0) (hM : 0 < M) (hR : 0 < R) :
    -2*(∑ j, ‖d‖ * ‖q j‖) - projectionLoss d q c ≤
      ∑ j, ⟪q j,d⟫ * max (log (R * ‖q j‖/(c j*M))) 0 := by
  let D := ∑ j, ‖d‖ * ‖q j‖
  have hg (j) : |⟪q j,d⟫| ≤ ‖d‖ * ‖q j‖ := by
    rw [mul_comm]
    exact abs_real_inner_le_norm _ _
  have hw : 0 ≤ ∑ j, ⟪q j,d⟫ := by
    rw [←sum_inner,hq,real_inner_smul_left,real_inner_self_eq_norm_sq]
    exact mul_nonneg hl (sq_nonneg _)
  have hD : 0 ≤ D := sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  let a := log (R*D/(‖d‖*M))
  have ht := projection_clip hg hc hs hw hD a
  rw [show -2*(∑ j, ‖d‖ * ‖q j‖) = -D - D by unfold D; ring]
  refine ht.trans_eq (sum_congr rfl fun j _ => ?_)
  by_cases hj : ⟪q j,d⟫ = 0
  · rw [hj,zero_mul,zero_mul]
  have h₀ := (abs_pos.mpr hj).trans_le (hg j)
  have hp : 0 < D := h₀.trans_le (single_le_sum
    (f := fun j => ‖d‖ * ‖q j‖) (fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mem_univ j))
  have hd : ‖d‖ ≠ 0 := left_ne_zero_of_mul h₀.ne'
  have hq' : ‖q j‖ ≠ 0 := right_ne_zero_of_mul h₀.ne'
  have hc' : c j ≠ 0 := fun hi => h₀.ne' (hz j hi)
  have h₁ := div_ne_zero h₀.ne' (mul_ne_zero hc' hp.ne')
  have h₂ := div_ne_zero (mul_ne_zero hR.ne' hp.ne') (mul_ne_zero hd hM.ne')
  change _ * max (log (‖d‖ * ‖q j‖/(c j*D)) + a) 0 = _
  unfold a
  rw [←log_mul h₁ h₂]
  have e : ‖d‖ * ‖q j‖/(c j*D) * (R*D/(‖d‖*M)) = R * ‖q j‖/(c j*M) := by
    field_simp
  rw [e]

end UniqueCFT.Rigidity.Velocity.Circuit
end
