module

public import UniqueCFT.Lattice.Report.Null.Order.Control
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Select an inner radius by an integer inequality. Its prescribed
power costs at most one outer power. Conversely any outer polynomial
cost can be paid by a larger fixed power of the inner radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Truncation

open scoped Classical

def inner (L j : ℕ) := Nat.findGreatest (fun m => cost m ^ L ≤ cost j) j

theorem inner_le (L j : ℕ) : inner L j ≤ j := Nat.findGreatest_le _

theorem inner_cost (L j : ℕ) : cost (inner L j) ^ L ≤ cost j := by
  have h0 : cost 0 ^ L ≤ cost j := by
    rw [cost,Nat.cast_zero,add_zero,one_pow]
    exact one_le_cost j
  exact Nat.findGreatest_spec (P := fun k => cost k ^ L ≤ cost j) (Nat.zero_le j) h0

theorem outer_cost (L j : ℕ) : cost j ≤ (2*cost (inner L j))^(L+1) := by
  let m := inner L j
  have ht : 1 ≤ 2 * cost m := one_le_mul_of_one_le_of_one_le one_le_two (one_le_cost _)
  rcases eq_or_lt_of_le (inner_le L j) with h|h
  · exact le_trans (by rw [h]; exact le_mul_of_one_le_left (cost_pos j).le one_le_two)
      (le_self_pow₀ ht (Nat.succ_ne_zero _))
  have hp : cost j < cost (m+1) ^ L :=
    lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun k => cost k ^ L ≤ cost j)
      (Nat.lt_succ_self m) h)
  have hs : cost (m+1) ≤ 2 * cost m := by
    simp only [cost,Nat.cast_add,Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  exact hp.le.trans ((pow_le_pow_left₀ (cost_pos _).le hs L).trans
    (pow_le_pow_right₀ ht (Nat.le_succ L)))

theorem pay_outer (L j d t : ℕ) {C D x y : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x)
    (hy : y ≤ C * cost j ^ t * x)
    (hb : cost (inner L j) ^ ((L+1)*(d+t)) * x ≤ D) :
    cost j ^ d * y ≤ C * (2:ℝ)^((L+1)*(d+t)) * D := by
  have hp := cost_pos j
  refine (mul_le_mul_of_nonneg_left hy (by positivity)).trans ?_
  rw [show cost j ^ d * (C * cost j ^ t * x) = C * (cost j ^ (d+t) * x) by
    rw [pow_add]; ring]
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le (outer_cost L j) (d+t)) hx).trans ?_
  rw [←pow_mul,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem pay_inner (L j d : ℕ) {C D x y : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hx : x ≤ D * cost (inner L j) ^ L)
    (hy : cost j ^ (d+1) * y ≤ C * x) :
    cost j ^ d * y ≤ C * D := by
  apply le_of_mul_le_mul_left _ (cost_pos j)
  rw [←mul_assoc,←pow_succ']
  refine hy.trans ((mul_le_mul_of_nonneg_left (hx.trans
    (mul_le_mul_of_nonneg_left (inner_cost L j) hD)) hC).trans_eq ?_)
  ring

end UniqueCFT.Report.Null.Truncation
end
