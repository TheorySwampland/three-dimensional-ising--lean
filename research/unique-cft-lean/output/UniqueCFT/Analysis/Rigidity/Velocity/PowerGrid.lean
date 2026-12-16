module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A finite set of rational comparisons detects a ratio of logarithms
on a prescribed compact range. Only the two grid points on the sides
of the argument enter the estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set

variable {x y e d a b T : ℝ} {m N : ℕ}

theorem clipped_grid (hx : 0 ≤ x) (hy : 0 ≤ y) (hT : 0 ≤ T)
    (hN : 0 < N) (hm : (N:ℝ)*T + 1 ≤ m)
    (h : ∀ k : ℕ, 0 < k → k ≤ m →
      ((k:ℝ) ≤ N*x → (k:ℝ) ≤ N*y + 1) ∧
      (N*x ≤ (k:ℝ) → N*y ≤ (k:ℝ) + 1)) :
    |min T x - min T y| ≤ 2/(N:ℝ) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  apply (le_div_iff₀ hp).mpr
  rw [mul_comm,← abs_of_pos hp,← abs_mul,abs_le]
  constructor
  · rcases le_total T x with ht|ht
    · rw [min_eq_left ht]
      linarith only [mul_le_mul_of_nonneg_left (min_le_left T y) hp.le]
    let k := ⌊(N:ℝ)*x⌋₊
    have hl : (k:ℝ) ≤ N*x := Nat.floor_le (mul_nonneg hp.le hx)
    have hr : N*x < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have hm' : k+1 ≤ m := by
      have hd := mul_le_mul_of_nonneg_left ht hp.le
      exact_mod_cast (show (k:ℝ)+1 ≤ m by linarith only [hl,hd,hm])
    have hh := (h _ (Nat.succ_pos k) hm').2 (by push_cast; exact hr.le)
    rw [min_eq_right ht]
    push_cast at hh
    linarith only [hl,hh,mul_le_mul_of_nonneg_left (min_le_right T y) hp.le]
  rcases le_total T y with ht|ht
  · rw [min_eq_left ht]
    linarith only [mul_le_mul_of_nonneg_left (min_le_left T x) hp.le]
  let k := ⌊(N:ℝ)*min T x⌋₊
  have hl : (k:ℝ) ≤ N*min T x := Nat.floor_le (mul_nonneg hp.le (le_min hT hx))
  have hr : N*min T x < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hm' : k ≤ m := by
    have hd := mul_le_mul_of_nonneg_left (min_le_left T x) hp.le
    exact_mod_cast (show (k:ℝ) ≤ m by linarith only [hl,hd,hm])
  have hh : (k:ℝ) ≤ N*y + 1 := by
    rcases (Nat.zero_le k).eq_or_lt with hz|hk
    · rw [← hz,Nat.cast_zero]
      exact add_nonneg (mul_nonneg hp.le hy) zero_le_one
    exact (h _ hk hm').1 (hl.trans (mul_le_mul_of_nonneg_left (min_le_right T x) hp.le))
  rw [min_eq_right ht]
  linarith only [hr,hh]

theorem log_grid (he : 0 < e) (he' : e < 1) (hd : 0 < d) (hd' : d < 1)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hT : 0 ≤ T) (hN : 0 < N)
    (hm : (N:ℝ)*T + 1 ≤ m)
    (h : ∀ k : ℕ, 0 < k → k ≤ m →
      (e^N ≤ d^k → 2*k*b ≤ 2*N*a + 1) ∧
      (d^k ≤ e^N → 2*N*a ≤ 2*k*b + 1)) :
    |min T (Real.log e/Real.log d) - min T (a/b)| ≤ 2/(N:ℝ) := by
  have hp := Real.log_neg hd hd'
  have hq := Real.log_neg he he'
  have hp' := zero_lt_one.trans_le hb
  refine clipped_grid (div_nonneg_of_nonpos hq.le hp.le)
    (div_nonneg (zero_le_one.trans ha) hp'.le) hT hN hm ?_
  intro k hk hkm
  have hv : e^N ≤ d^k ↔ (N:ℝ) * Real.log e ≤ k * Real.log d := by
    rw [← Real.log_pow,← Real.log_pow,Real.log_le_log_iff (by positivity) (by positivity)]
  have hu : d^k ≤ e^N ↔ (k:ℝ) * Real.log d ≤ N * Real.log e := by
    rw [← Real.log_pow,← Real.log_pow,Real.log_le_log_iff (by positivity) (by positivity)]
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff_of_neg hp,div_le_iff_of_neg hp]
  constructor
  · intro ht
    have hs := (h _ hk hkm).1 (hv.mpr ht)
    rw [div_add_one hp'.ne',le_div_iff₀ hp']
    linarith only [hb,hs]
  intro ht
  have hs := (h _ hk hkm).2 (hu.mpr ht)
  rw [div_le_iff₀ hp']
  linarith only [hb,hs]

end UniqueCFT.Rigidity.Velocity
end
