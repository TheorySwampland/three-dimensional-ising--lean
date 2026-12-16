module

public import UniqueCFT.Lattice.Mirror.Cover.Band

/-! The dyadic decomposition of the positive half of a cube boundary
has disjoint height bands and uniformly summable square-root weights. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror.Cover

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack

def levels (r : ℕ) : Finset ℕ := Finset.range (Nat.log 2 r + 1)

variable {r k : ℕ} {i : Fin 3} {x : Site}

theorem mem_levels (hr : 0 < r) : k ∈ levels r ↔ 2 ^ k ≤ r := by
  rw [levels, Finset.mem_range, Nat.lt_succ_iff, Nat.le_log_iff_pow_le (by decide) hr.ne']

theorem exists_level (hr : 0 < r) (hx : latticeRadius x = r) (hi : 0 < x i) :
    ∃ k ∈ levels r, Band r (2 ^ k) i x := by
  have ht : 0 < (x i).toNat := by omega
  have hlo := Nat.pow_log_le_self 2 ht.ne'
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (x i).toNat
  rw [pow_succ, mul_comm] at hhi
  have hu := (coord_bound x i).trans hx.le
  exact ⟨Nat.log 2 (x i).toNat, (mem_levels hr).mpr (hlo.trans (by omega)), hx, hlo, hhi⟩

theorem Band.level (hx : Band r (2 ^ k) i x) : Nat.log 2 (x i).toNat = k := by
  apply Nat.log_eq_of_pow_le_of_lt_pow hx.2.1
  rw [pow_succ, mul_comm]
  exact hx.2.2

/-- Exact geometric summation up to a harmless absolute constant. -/
theorem sqrt_sum (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), Real.sqrt ((2 : ℝ)^k)) ≤
      4 * Real.sqrt ((2 : ℝ)^m) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ, Real.sqrt_mul (by positivity)]
    have h : (4 : ℝ) ≤ 3 * Real.sqrt 2 := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    linarith only [ih, mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg ((2 : ℝ)^m))]

theorem sqrt_level_sum (hr : 0 < r) :
    (∑ k ∈ levels r, Real.sqrt (((2 ^ k : ℕ) : ℝ) / r)) ≤ 4 := by
  have h : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  simp_rw [Real.sqrt_div (Nat.cast_nonneg _)]
  rw [← Finset.sum_div, div_le_iff₀ (Real.sqrt_pos.mpr h)]
  push_cast
  exact (sqrt_sum (Nat.log 2 r)).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by exact_mod_cast Nat.pow_log_le_self 2 hr.ne')) (by norm_num))

end UniqueCFT.Mirror.Cover
end
