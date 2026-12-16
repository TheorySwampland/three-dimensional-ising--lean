module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An interval for each child with a gap large enough to pay for
a change of branch. Differences within one child are unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open Set

def clock (B : ℕ) (r : ℝ) (j : Fin B) (z : ℝ) := 2*(j.val:ℝ)*r + z

theorem clock_same (B : ℕ) (r : ℝ) (i : Fin B) (z w : ℝ) :
    clock B r i z - clock B r i w = z-w := by
  rw [clock,clock,add_sub_add_left_eq_sub]

variable {B : ℕ} {r q z w : ℝ} {i j : Fin B}

theorem clock_mem (hr : 0 < r) (_hq : 0 < q) (hb : 4*(B:ℝ)*q ≤ 1) (j : Fin B)
    (hz : z ∈ Icc 0 (2*B*(q*r))) : clock B r j z ∈ Icc 0 (2*B*r) := by
  have hj : (j.val:ℝ)+1 ≤ B := by exact_mod_cast j.isLt
  refine ⟨add_nonneg (by positivity) hz.1,?_⟩
  unfold clock
  linarith only [hr,hz.2,mul_le_mul_of_nonneg_right hb hr.le,mul_le_mul_of_nonneg_right hj hr.le]

private theorem before (hr : 0 < r) (hb : 4*(B:ℝ)*q ≤ 1) (h : i < j)
    (hz : z ∈ Icc 0 (2*B*(q*r))) (hw : w ∈ Icc 0 (2*B*(q*r))) :
    r ≤ clock B r j w - clock B r i z := by
  have hj : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast h
  unfold clock
  linarith only [hr,hz.2,hw.1,mul_le_mul_of_nonneg_right hb hr.le,
    mul_le_mul_of_nonneg_right hj hr.le]

theorem clock_gap (hr : 0 < r) (_hq : 0 < q) (hb : 4*(B:ℝ)*q ≤ 1) (hij : i ≠ j)
    (hz : z ∈ Icc 0 (2*B*(q*r))) (hw : w ∈ Icc 0 (2*B*(q*r))) :
    r ≤ |clock B r i z - clock B r j w| := by
  rcases lt_or_gt_of_ne hij with h|h
  · rw [abs_sub_comm]
    exact (before hr hb h hz hw).trans (le_abs_self _)
  exact (before hr hb h hw hz).trans (le_abs_self _)

end UniqueCFT.Rigidity.Velocity.Grove
end
