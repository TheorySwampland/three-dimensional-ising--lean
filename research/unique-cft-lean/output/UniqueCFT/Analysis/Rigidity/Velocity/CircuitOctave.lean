module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitLogArc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Approximate the logarithm of the chord length by counting the
dyadic scales at which its elapsed length is small. Only a bound
on the chord length is required at the upper end of the range. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Real
open scoped RealInnerProductSpace

def level (B : ℝ) (i : ℕ) := B*2^i

def countBelow (B : ℝ) (k : ℕ) (d : ℝ) :=
  ∑ i ∈ range k, if d ≤ level B i then (1:ℝ) else 0

variable {B d : ℝ} {k : ℕ}

theorem level_nonneg (hb : 0 ≤ B) (i : ℕ) : 0 ≤ level B i :=
  mul_nonneg hb (by positivity)

theorem level_succ (B : ℝ) (i : ℕ) : level B (i+1) = 2*level B i := by
  unfold level
  ring

theorem level_mono (hb : 0 ≤ B) : Monotone (level B) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [level_succ]
  linarith only [level_nonneg hb i]

theorem countBelow_zero (hb : 0 ≤ B) (h : level B k < d) :
    countBelow B k d = 0 :=
  sum_eq_zero fun _ hi =>
    ite_eq_right ((level_mono hb (mem_range.mp hi).le).trans_lt h).not_ge

theorem log_countBelow (hb : 0 < B) (hd : B ≤ d) (h : d ≤ level B k) :
    |log (level B k)-log d-log 2 * countBelow B k d| ≤ log 2 := by
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  have hd' := hb.trans_le hd
  induction k with
  | zero =>
    have h' : d = B := le_antisymm (by simpa [level] using h) hd
    simpa [level,h',countBelow] using ht.le
  | succ k ih =>
    have hs : 0 < level B k := mul_pos hb (by positivity)
    rw [level_succ,log_mul (by norm_num : (2:ℝ) ≠ 0) hs.ne',
      countBelow,sum_range_succ]
    change |log 2 + log (level B k) - log d - log 2 *
      (countBelow B k d + if d ≤ level B k then 1 else 0)| ≤ log 2
    rcases le_or_gt d (level B k) with ha|ha
    · rw [ite_eq_left ha,mul_add,mul_one,show
        log 2 + log (level B k) - log d - (log 2 * countBelow B k d + log 2) =
        log (level B k) - log d - log 2 * countBelow B k d by ring]
      exact ih ha
    rw [ite_eq_right ha.not_ge,countBelow_zero hb.le ha,add_zero,mul_zero,sub_zero]
    have hu := log_le_log hd' h
    rw [level_succ,log_mul (by norm_num : (2:ℝ) ≠ 0) hs.ne'] at hu
    rw [abs_of_nonneg (sub_nonneg.mpr hu)]
    linarith only [log_lt_log hs ha]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem log_count_error {x y : E} (hb : 0 < B)
    (he : ‖y‖ ≤ d) (hd : 0 < d → B ≤ d) (h : ‖y‖ ≤ level B k) :
    |(log (level B k)-log ‖y‖-log 2 * countBelow B k d) * ⟪x,y⟫| ≤ 2*(d*‖x‖) := by
  have hd₀ := (norm_nonneg _).trans he
  by_cases hy : y = 0
  · rw [hy,inner_zero_right,mul_zero,abs_zero]
    positivity
  have hd' := (norm_pos_iff.mpr hy).trans_le he
  rcases le_or_gt d (level B k) with ht|ht
  · have h₁ := log_countBelow hb (hd hd') ht
    have hx : |(log (level B k)-log d-log 2 * countBelow B k d)*⟪x,y⟫| ≤ d*‖x‖ := by
      rw [abs_mul]
      have h₂ := h₁.trans ((log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans
        (by norm_num : (2:ℝ)-1 ≤ 1))
      refine (mul_le_of_le_one_left (abs_nonneg _) h₂).trans ?_
      exact (abs_real_inner_le_norm _ _).trans (by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right he (norm_nonneg _))
    rw [show (log (level B k)-log ‖y‖-log 2 * countBelow B k d)*⟪x,y⟫ =
      (log (level B k)-log d-log 2 * countBelow B k d)*⟪x,y⟫ -
      (log ‖y‖-log d)*⟪x,y⟫ by ring,two_mul]
    exact (abs_sub _ _).trans (add_le_add hx (arc_norm_gap he))
  rw [countBelow_zero hb.le ht,mul_zero,sub_zero,← neg_sub,neg_mul,abs_neg]
  exact (arc_norm_gap h).trans (by
    rw [two_mul]
    exact (mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity)))

end UniqueCFT.Rigidity.Velocity.Circuit
end
