module

public import UniqueCFT.Entropy.SSA.Definition
import Mathlib.Tactic.Linarith

/-! Bounds for the entropy of a trace-one matrix, including singular states. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

theorem entropy_nonneg (h : A.PosSemidef) (ht : A.trace = 1) :
    0 ≤ entropy A := by
  rw [entropy_eq h.isHermitian, neg_nonneg]
  refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos
    (h.eigenvalues_nonneg i) (Real.log_nonpos (h.eigenvalues_nonneg i) ?_)
  rw [← ht, trace_eq h.isHermitian]
  exact Finset.single_le_sum (fun j _ => h.eigenvalues_nonneg j) (Finset.mem_univ i)

private theorem log_lower {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) :
    x - d⁻¹ - x * Real.log d ≤ x * Real.log x := by
  rcases hx.eq_or_lt with hx | hx
  · simp [← hx, hd.le]
  have h := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (div_pos (inv_pos.mpr hd) hx)) hx.le
  rw [Real.log_div (inv_ne_zero hd.ne') hx.ne', Real.log_inv, sub_mul (d⁻¹ / x),
    div_mul_cancel₀ _ hx.ne'] at h
  linarith

theorem entropy_le_log_card (h : A.PosSemidef) (ht : A.trace = 1) :
    entropy A ≤ Real.log (Fintype.card ι) := by
  have hsum := (trace_eq h.isHermitian).symm.trans ht
  have hne : Nonempty ι := by
    rcases isEmpty_or_nonempty ι with hi | hi
    · simp at hsum
    · exact hi
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hle := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => log_lower hd (h.eigenvalues_nonneg i))
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hd.ne'] at hle
  rw [entropy_eq h.isHermitian]
  linarith

end UniqueCFT.Entropy
end
