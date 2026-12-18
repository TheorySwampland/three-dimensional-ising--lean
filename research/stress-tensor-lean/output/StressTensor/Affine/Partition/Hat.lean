module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A compactly supported one-dimensional partition on a finite progression. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Partition

def hat (w t : ℝ) : ℝ := max (1 - |t| / w) 0

variable {w t u : ℝ}

theorem hat_nonneg (w t : ℝ) : 0 ≤ hat w t := le_max_right _ _

theorem hat_le (hw : 0 < w) (t : ℝ) : hat w t ≤ 1 :=
  max_le (sub_le_self _ (div_nonneg (abs_nonneg _) hw.le)) zero_le_one

theorem hat_zero (hw : 0 < w) (ht : w ≤ |t|) : hat w t = 0 :=
  max_eq_right (sub_nonpos.mpr ((one_le_div hw).mpr ht))

theorem hat_dif (hw : 0 < w) (t u : ℝ) :
    |hat w t - hat w u| ≤ |t - u| / w := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hw]
  exact div_le_div_of_nonneg_right
    ((abs_abs_sub_abs_le _ _).trans_eq (abs_sub_comm u t)) hw.le

private theorem hat_pair (hw : 0 < w) (ht : 0 ≤ t) (hu : t ≤ w) :
    hat w t + hat w (t-w) = 1 := by
  have ht' : t / w ≤ 1 := (div_le_one hw).mpr hu
  have hu' : -(t-w) / w ≤ 1 := (div_le_one hw).mpr (by linarith)
  rw [hat, hat, abs_of_nonneg ht, abs_of_nonpos (sub_nonpos.mpr hu),
    max_eq_left (sub_nonneg.mpr ht'), max_eq_left (sub_nonneg.mpr hu')]
  field_simp
  ring

theorem hat_sum (hw : 0 < w) (N : ℕ) (ht : |t| < w*N) :
    ∑ k ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), hat w (t - w*k) = 1 := by
  let q := ⌊t / w⌋
  have lo : (q : ℝ) * w ≤ t := (le_div_iff₀ hw).mp (Int.floor_le _)
  have hi : t < ((q : ℝ) + 1) * w := (div_lt_iff₀ hw).mp (Int.lt_floor_add_one _)
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ht
  have hq : -(N:ℤ) ≤ q := by
    refine Int.le_floor.mpr ((le_div_iff₀ hw).mpr ?_)
    push_cast
    linarith
  have hq' : q < (N:ℤ) := by
    refine Int.floor_lt.mpr ((div_lt_iff₀ hw).mpr ?_)
    push_cast
    linarith
  have hsub : ({q, q + 1} : Finset ℤ) ⊆ Finset.Icc (-(N:ℤ)) (N:ℤ) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_Icc]
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (show q ≠ q + 1 by omega), Int.cast_add, Int.cast_one,
      show t - w * ((q : ℝ) + 1) = (t-w*q)-w by ring]
    exact hat_pair hw (by linarith) (by linarith)
  intro k _ hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  apply hat_zero hw
  rcases le_or_gt k q with h | h
  · have hk' : (k:ℝ) + 1 ≤ q := by exact_mod_cast (show k + 1 ≤ q by omega)
    exact le_trans (by linarith only [lo, mul_le_mul_of_nonneg_right hk' hw.le]) (le_abs_self _)
  · have hk' : (q:ℝ) + 2 ≤ k := by exact_mod_cast (show q + 2 ≤ k by omega)
    exact le_trans (by linarith only [hi, mul_le_mul_of_nonneg_right hk' hw.le]) (neg_le_abs _)

end StressTensor.Affine.Partition
end
