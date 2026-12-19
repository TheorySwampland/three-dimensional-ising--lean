module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The energy weight, cubic point growth and the cost of summing bands.
The comparison constant is independent of the graph order. The power
remaining after transferring all graph weights to the input is two. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Schur

def weight (m i : ℕ) : ℝ := (1 + (i : ℝ)) ^ m

def growth (i l : ℕ) : ℝ := (1 + (i : ℝ) + l) ^ 3

def gap (i l : ℕ) : ℝ := 1 + |(i : ℝ) - l|

def kernel (i l : ℕ) : ℝ := 1 / gap i l ^ 2

def mass : ℝ := ∑' n : ℤ, 1 / (1 + |(n : ℝ)|) ^ 2

def cost : ℝ := 8 * mass

theorem weight_pos (m i : ℕ) : 0 < weight m i := by unfold weight; positivity

theorem growth_pos (i l : ℕ) : 0 < growth i l := by unfold growth; positivity

theorem gap_pos (i l : ℕ) : 0 < gap i l := by unfold gap; positivity

theorem kernel_pos (i l : ℕ) : 0 < kernel i l := by unfold kernel gap; positivity

theorem gap_comm (i l : ℕ) : gap i l = gap l i := by rw [gap, gap, abs_sub_comm]

theorem kernel_comm (i l : ℕ) : kernel i l = kernel l i := by rw [kernel, kernel, gap_comm]

theorem transfer (i l : ℕ) : 1 + (i : ℝ) ≤ (1 + (l : ℝ)) * gap i l := by
  unfold gap
  have h : 0 ≤ (l : ℝ) * |(i : ℝ) - l| := by positivity
  linarith only [h, le_abs_self ((i : ℝ) - l)]

theorem weighted (m i l : ℕ) :
    weight m i * growth i l / gap i l ^ (m + 5) ≤
      8 * weight (m + 3) l / gap i l ^ 2 := by
  have hp := gap_pos i l
  have ha := transfer i l
  have hb : 1 + (i : ℝ) + l ≤ 2 * ((1 + (l : ℝ)) * gap i l) := by
    have hh : 0 ≤ (1 + (l : ℝ)) * |(i : ℝ) - l| := by positivity
    unfold gap at *
    linarith only [ha, hh]
  have hc := mul_le_mul (pow_le_pow_left₀ (by positivity) ha m)
    (pow_le_pow_left₀ (by positivity) hb 3) (by positivity) (by positivity)
  refine (div_le_div_of_nonneg_right hc (pow_pos hp (m + 5)).le).trans_eq ?_
  rw [weight, show m + 5 = m + 3 + 2 by rfl, pow_add (gap i l) (m + 3) 2,
    mul_pow (2:ℝ), mul_left_comm, ← pow_add, mul_pow, ← mul_assoc,
    mul_comm (gap i l ^ (m + 3)) (gap i l ^ 2)]
  rw [mul_div_mul_right _ _ (pow_pos hp (m + 3)).ne']
  norm_num

theorem summable_integer :
    Summable (fun n : ℤ => 1 / (1 + |(n : ℝ)|) ^ 2) := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))
  have ha (n : ℕ) : |(n : ℝ)| = n := abs_of_nonneg (by positivity)
  apply Summable.of_nat_of_neg
  · simpa only [Int.cast_natCast, Nat.cast_add, Nat.cast_one, ha,
      add_comm (1 : ℝ)] using h
  · simpa only [Int.cast_neg, abs_neg, Int.cast_natCast, Nat.cast_add, Nat.cast_one,
      ha, add_comm (1 : ℝ)] using h

theorem mass_pos : 0 < mass := by
  have h := summable_integer.sum_le_tsum {0} (fun _ _ => by positivity)
  simp only [Finset.sum_singleton, Int.cast_zero, abs_zero, add_zero, one_pow, div_one] at h
  exact zero_lt_one.trans_le h

theorem cost_pos : 0 < cost := mul_pos (by norm_num) mass_pos

theorem row_sum (i : ℕ) (s : Finset ℕ) : ∑ l ∈ s, kernel i l ≤ mass := by
  let f : ℕ → ℤ := fun l => (i : ℤ) - l
  have hi : Function.Injective f := by
    intro j k h
    unfold f at h
    omega
  have h := summable_integer.sum_le_tsum (s.image f) (fun _ _ => by positivity)
  rw [Finset.sum_image hi.injOn] at h
  simpa only [f, Int.cast_sub, Int.cast_natCast, kernel, gap, mass] using h

theorem col_sum (l : ℕ) (s : Finset ℕ) : ∑ i ∈ s, kernel i l ≤ mass := by
  simpa only [kernel_comm l] using row_sum l s

theorem row (i : ℕ) : Summable (kernel i) ∧ ∑' l, kernel i l ≤ mass := by
  have hs := summable_of_sum_le (f := kernel i) (fun l => (kernel_pos i l).le) (row_sum i)
  exact ⟨hs, hs.tsum_le_of_sum_le (row_sum i)⟩

theorem col (l : ℕ) :
    Summable (fun i => kernel i l) ∧ ∑' i, kernel i l ≤ mass := by
  simpa only [show kernel l = (fun i => kernel i l) from funext (kernel_comm l)] using row l

end StressTensor.IsingIII.RealTime.Schur
end
