module

public import UniqueCFT.Analysis.Semigroup.Smooth
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Factorial bounds in operator norm. Split off one fixed positive
time for each differentiation and estimate that factor by the slope
bound for a symmetric contraction semigroup. -/

@[expose] public section
noncomputable section
namespace StressTensor.RadialAnalytic

open Set Filter UniqueCFT
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ → H →L[ℝ] H} (d : SymmetricSemigroup.Laws T) {s t a : ℝ}

include d

omit [CompleteSpace H] in
theorem deriv_bound (hs : 0 < s) : ‖deriv T s‖ ≤ (s/2)⁻¹ := by
  apply norm_deriv_le_of_lip' (by positivity)
  filter_upwards [Ici_mem_nhds (half_lt_self hs)] with x hx
  rw [Real.norm_eq_abs]
  exact d.norm_sub (half_pos hs) hx (half_lt_self hs).le

theorem split_deriv (n : ℕ) (hs : 0 < s) (ht : 0 < t) :
    iteratedDeriv (n+1) T (s+t) = deriv T s * iteratedDeriv n T t := by
  have he : (fun x => deriv T (s+x)) =ᶠ[𝓝 t] (fun x => deriv T s * T x) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact d.deriv_add hs hx
  have hm := he.iteratedDeriv_eq n
  rw [iteratedDeriv_comp_const_add,
    iteratedDeriv_const_mul _ ((d.contDiffOn n).contDiffAt (Ioi_mem_nhds ht))] at hm
  rw [iteratedDeriv_succ']
  exact hm

theorem split_norm (n : ℕ) (hs : 0 < s) (ht : n*s < t) :
    ‖iteratedDeriv n T t‖ ≤ ((s/2)⁻¹)^n := by
  induction n generalizing t with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at ht
    rw [iteratedDeriv_zero, pow_zero]
    exact d.contract t ht.le
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at ht
    have h := lt_sub_iff_add_lt.mpr ht
    have ht' : 0 < t-s := lt_of_le_of_lt (by positivity) h
    have he := split_deriv d n hs ht'
    rw [add_sub_cancel] at he
    rw [he,pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul (deriv_bound d hs) (ih h)
      (norm_nonneg _) (by positivity))

theorem factorial_bound (n : ℕ) (ha : 0 < a) (ht : a < t) :
    ‖iteratedFDeriv ℝ n T t‖ ≤ (n.factorial : ℝ) * (Real.exp 1 * (2/a))^n := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  by_cases hn : n = 0
  · subst n
    simpa using d.contract _ (ha.trans ht).le
  have hnp : 0 < (n:ℝ) := by positivity
  have h := split_norm d n (show 0 < a/n by positivity)
    (show (n:ℝ)*(a/n) < t by rw [mul_div_cancel₀ _ hnp.ne']; exact ht)
  have hfac : (n:ℝ)^n ≤ n.factorial * (Real.exp 1)^n := by
    rw [← Real.exp_natCast_mul, mul_one, mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp n hnp.le n)
  rw [show (a/n/2)⁻¹ = n * (2/a) by field_simp, mul_pow] at h
  rw [mul_pow, ← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right hfac (by positivity))

theorem remainder_bound (n : ℕ) (ha : 0 < a) (ht : 2*a < t) :
    ‖iteratedFDeriv ℝ (n+1) T t‖ ≤
      (a/2)⁻¹ * ((n.factorial : ℝ) * (Real.exp 1 * (2/a))^n) := by
  have ht' : a < t-a := by linarith
  have he := split_deriv d n ha (ha.trans ht')
  rw [add_sub_cancel] at he
  have h := factorial_bound d n ha ht'
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, he]
  exact (norm_mul_le _ _).trans (mul_le_mul (deriv_bound d ha) h (norm_nonneg _) (by positivity))

end StressTensor.RadialAnalytic
end
