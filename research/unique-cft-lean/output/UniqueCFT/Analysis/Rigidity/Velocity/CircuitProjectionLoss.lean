module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Signed projection of a packet flow. The positive logarithmic
cost is bounded by the reference mass. Only negative projected
flows need a separate concentration estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Real

variable {J : Type*} [Fintype J] {x y z : ℝ}

def log_loss (g f c : J → ℝ) (W : ℝ) :=
  ∑ j, max (-(g j)) 0 * max (log (f j/(c j*W))) 0

theorem log_debit (hx : 0 ≤ x) (hy : x ≤ y) (hz : 0 ≤ z) :
    -z ≤ x * log (y/z) := by
  rcases hx.eq_or_lt with h|h
  · rw [←h,zero_mul]; exact neg_nonpos.mpr hz
  have hp := h.trans_le hy
  have hh := mul_le_mul_of_nonneg_left (log_le_self (div_nonneg hz hp.le)) hx
  rw [←inv_div,log_inv,mul_neg,inv_div] at hh
  have ht : x * (z/y) ≤ z := by
    rw [←mul_div_assoc,div_le_iff₀ hp,mul_comm x]
    exact mul_le_mul_of_nonneg_left hy hz
  exact neg_le_neg_iff.mp (by simpa only [neg_neg] using hh.trans ht)

theorem projected_log (hg : |x| ≤ y) (hz : 0 ≤ z) :
    -z - max (-x) 0 * max (log (y/z)) 0 ≤ x * log (y/z) := by
  rcases le_total 0 x with h|h
  · rw [max_eq_right (neg_nonpos.mpr h),zero_mul,sub_zero]
    exact log_debit h ((le_abs_self x).trans hg) hz
  rw [max_eq_left (neg_nonneg.mpr h),neg_mul,sub_neg_eq_add]
  exact (add_le_of_nonpos_left (neg_nonpos.mpr hz)).trans
    (mul_le_mul_of_nonpos_left (le_max_left _ _) h)

theorem log_loss_change (hx : 0 ≤ x) (hy : x ≤ y) (hz : 0 ≤ z) :
    x * max (log (y/z)) 0 ≤ y + x * max (log (x/z)) 0 := by
  have hy' := hx.trans hy
  rcases hx.eq_or_lt with h|h
  · rw [←h,zero_mul,zero_mul,add_zero]; exact hy'
  rcases hz.eq_or_lt with hz|hz
  · simp only [←hz,div_zero,log_zero,max_self,mul_zero,add_zero]; exact hy'
  have hp := h.trans_le hy
  have hv : log (y/z) = log (y/x) + log (x/z) := by
    rw [log_div hp.ne' hz.ne',log_div hp.ne' h.ne',log_div h.ne' hz.ne']
    ring
  have hu : x * log (y/x) ≤ y := by
    refine (mul_le_mul_of_nonneg_left (log_le_self (div_nonneg hy' hx)) hx).trans_eq ?_
    exact mul_div_cancel₀ _ h.ne'
  rcases le_total 0 (log (y/z)) with ht|ht
  · rw [max_eq_left ht,hv,mul_add]
    exact add_le_add hu (mul_le_mul_of_nonneg_left (le_max_left _ _) hx)
  rw [max_eq_right ht,mul_zero]
  exact add_nonneg hy' (mul_nonneg hx (le_max_right _ _))

variable {g f c : J → ℝ} {W : ℝ}

theorem projection_entropy (hg : ∀ j, |g j| ≤ f j)
    (hc : ∀ j, 0 ≤ c j) (hs : ∑ j, c j = 1) (hw : 0 ≤ W) :
    -W - log_loss g f c W ≤ ∑ j, g j * log (f j/(c j*W)) := by
  have h := sum_le_sum (s := univ) fun j _ => projected_log (hg j) (mul_nonneg (hc j) hw)
  rw [sum_sub_distrib,sum_neg_distrib,←sum_mul,hs,one_mul] at h
  exact h

theorem projection_entropy_scalar (hg : ∀ j, |g j| ≤ f j)
    (hc : ∀ j, 0 ≤ c j) (hs : ∑ j, c j = 1) (hw : 0 ≤ W) :
    -W - (∑ j, f j) - log_loss g (fun j => max (-g j) 0) c W ≤
      ∑ j, g j * log (f j/(c j*W)) := by
  have h₁ : log_loss g f c W ≤ (∑ j, f j) + log_loss g (fun j => max (-g j) 0) c W := by
    unfold log_loss
    rw [←sum_add_distrib]
    exact sum_le_sum fun j _ => log_loss_change (le_max_right _ _)
      (max_le ((neg_le_abs _).trans (hg j)) ((abs_nonneg _).trans (hg j)))
      (mul_nonneg (hc j) hw)
  linarith only [h₁,projection_entropy hg hc hs hw]

end UniqueCFT.Rigidity.Velocity.Circuit
end
