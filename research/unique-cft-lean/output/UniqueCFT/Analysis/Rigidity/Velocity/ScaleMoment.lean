module

public import UniqueCFT.Analysis.Rigidity.Velocity.RateRay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Samples at different radii can all use the speed at their
weighted root mean square radius. The mean error is bounded by
twice this radius times the logarithmic Lipschitz constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Blend

open Set Finset

variable {u : ℝ → ℝ} {C L r s : ℝ}

theorem compare_radius (h : Blend u C L) (hL : 0 ≤ L) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (|u (Real.log r)-u (Real.log s)| *r)*s ≤ L*(r^2+s^2) := by
  rcases le_total r s with he|he
  · refine (mul_le_mul_of_nonneg_right (h.log_drop hL hr he) hs).trans ?_
    linarith only [mul_nonneg hL (sq_nonneg r),mul_nonneg hL (mul_nonneg hr hs)]
  rw [abs_sub_comm,mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (h.log_drop hL hs he) hr).trans ?_
  linarith only [mul_nonneg hL (sq_nonneg s),mul_nonneg hL (mul_nonneg hr hs)]

variable {ι : Type*} [Fintype ι] {p d : ι → ℝ}

theorem first_moment (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hs : 0 ≤ s) (he : ∑ i, p i * (d i)^2 = s^2) : ∑ i, p i*d i ≤ s := by
  have ht' := (sum_nonneg (s := univ) fun i _ => mul_nonneg (hp i)
    (sq_nonneg (d i-∑ j, p j*d j)))
  let A := ∑ j, p j*d j
  have h (i : ι) : p i * (d i-A)^2 = p i*(d i)^2-(p i*d i)*(2*A)+p i*A^2 := by ring
  change 0 ≤ ∑ i, p i*(d i-A)^2 at ht'
  simp only [h,sum_add_distrib,sum_sub_distrib] at ht'
  rw [← sum_mul,← sum_mul,ht,one_mul] at ht'
  unfold A at ht'
  by_contra! hn
  linarith only [ht',he,pow_lt_pow_left₀ hn hs (by decide : (2:ℕ) ≠ 0)]

theorem spread (h : Blend u C L) (hL : 0 ≤ L) (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) (hd : ∀ i, 0 ≤ d i) (hs : 0 ≤ s)
    (he : ∑ i, p i*(d i)^2 = s^2) :
    ∑ i, p i*(|u (Real.log (d i))-u (Real.log s)| *d i) ≤ 2*L*s := by
  rcases hs.eq_or_lt with hs|hs
  · rw [← hs,sq,zero_mul] at he
    have hz := (sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hp i) (sq_nonneg (d i))).mp he
    rw [← hs,mul_zero]
    apply le_of_eq
    apply sum_eq_zero
    intro i _
    rcases mul_eq_zero.mp (hz i (mem_univ _)) with h|h
    · rw [h,zero_mul]
    rw [sq_eq_zero_iff.mp h,mul_zero,mul_zero]
  apply le_of_mul_le_mul_right _ hs
  rw [sum_mul]
  calc
    _ ≤ ∑ i, p i*(L*((d i)^2+s^2)) := by
      refine sum_le_sum fun i _ => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.compare_radius hL (hd i) hs.le) (hp i)
    _ = _ := by
      simp_rw [mul_left_comm (p _) L]
      rw [← mul_sum]
      simp only [mul_add,sum_add_distrib]
      rw [← sum_mul,ht,one_mul,he]
      ring

end UniqueCFT.Rigidity.Velocity.Blend
end
