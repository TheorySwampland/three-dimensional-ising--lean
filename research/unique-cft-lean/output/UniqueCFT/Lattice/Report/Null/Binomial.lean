module

public import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity

/-! Nilpotent corrections to a scalar multiplier contribute only a
polynomial in the number of iterations. The inverse has the same
nilpotence order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open Finset

variable {V : Type*} [NormedRing V] {X Y : V} {m : ℕ}

private theorem truncate (h : X^m = 0) (k : ℕ) :
    (X+1)^k = ∑ i ∈ range m, (k.choose i) • (X^i) := by
  rw [(Commute.one_right X).add_pow]
  simp only [one_pow,mul_one,nsmul_eq_mul,Nat.cast_comm]
  rcases le_total (k+1) m with he | he
  · apply sum_subset (range_mono he)
    intro i _ hi
    have hi' := not_lt.mp (mt mem_range.mpr hi)
    rw [Nat.choose_eq_zero_of_lt hi',Nat.cast_zero,mul_zero]
  symm
  apply sum_subset (range_mono he)
  intro i _ hi
  have hi' := not_lt.mp (mt mem_range.mpr hi)
  rw [pow_eq_zero_of_le hi' h,zero_mul]

theorem unit_power_bound (h : (X-1)^m = 0) (k : ℕ) :
    ‖X^k‖ ≤ (∑ i ∈ range m, ‖(X-1)^i‖) * (1+(k:ℝ))^m := by
  have he := truncate h k
  rw [sub_add_cancel] at he
  rw [he,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  have hk : (k.choose i : ℝ) ≤ (1+(k:ℝ))^m := calc
    _ ≤ (k:ℝ)^i := by exact_mod_cast Nat.choose_le_pow k i
    _ ≤ (1+(k:ℝ))^i := pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) _
    _ ≤ (1+(k:ℝ))^m := pow_le_pow_right₀
      (le_add_of_nonneg_right (Nat.cast_nonneg _)) (mem_range.mp hi).le
  rw [mul_comm _ ((1+(k:ℝ))^m)]
  exact norm_nsmul_le.trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))

variable [NormedAlgebra ℝ V] {t : ℝ}

theorem scaled_power_bound (ht : 0 < t) (h : (X - t • (1:V))^m = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖X^k‖ ≤ C * (1+(k:ℝ))^m * t^k := by
  let W := t⁻¹ • X
  have hW : (W - 1)^m = 0 := by
    have he : W - 1 = t⁻¹ • (X - t • (1:V)) := by
      rw [smul_sub,inv_smul_smul₀ ht.ne']
    rw [he,smul_pow,h,smul_zero]
  refine ⟨_,sum_nonneg (s := range m) (fun i _ => norm_nonneg ((W-1)^i)),fun k => ?_⟩
  have he : X = t • W := (smul_inv_smul₀ ht.ne' X).symm
  rw [he,smul_pow,norm_smul,Real.norm_of_nonneg (pow_pos ht k).le,mul_comm]
  exact mul_le_mul_of_nonneg_right (unit_power_bound hW k) (pow_pos ht k).le

theorem inverse_power_zero (ht : 0 < t) (h : (X - t • (1:V))^m = 0)
    (h₁ : X*Y = 1) (h₂ : Y*X = 1) : (Y - t⁻¹ • (1:V))^m = 0 := by
  have hc : Commute Y (X - t • (1:V)) := by
    show Y * _ = _ * Y
    rw [mul_sub,sub_mul,h₁,h₂,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
  have he : Y - t⁻¹ • (1:V) = (-t⁻¹) • (Y * (X - t • (1:V))) := by
    rw [mul_sub,h₂,mul_smul_comm,mul_one,neg_smul,smul_sub,inv_smul_smul₀ ht.ne',neg_sub]
  rw [he,smul_pow,hc.mul_pow,h,mul_zero,smul_zero]

end UniqueCFT.Report.Null
end
