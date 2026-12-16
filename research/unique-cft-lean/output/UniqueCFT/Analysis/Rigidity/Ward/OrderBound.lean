module

public import UniqueCFT.Analysis.Rigidity.Ward.Difference
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite shift equation at a multiplier of modulus at most one
costs only polynomial growth. In particular it is negligible against
any positive power of a geometric mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Filter
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : ℕ → V} {m : ℕ} {q : ℝ}

theorem Order.polynomial_bound (h : Order q m u) (hq : |q| ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖u n‖ ≤ C*((n:ℝ)+1)^m := by
  induction m generalizing u with
  | zero =>
    rw [Order.zero] at h
    exact ⟨0,le_rfl,fun _ => by simp [h]⟩
  | succ m ih =>
    obtain ⟨C,hC,hc⟩ := ih (Order.succ.mp h)
    have hs (n : ℕ) : ‖u (n+1)‖ ≤ ‖u n‖ + C*((n:ℝ)+1)^m := by
      have he : u (n+1) = q • u n + difference q u n := by
        rw [difference_apply,add_sub_cancel]
      rw [he]
      refine (norm_add_le _ _).trans (add_le_add ?_ (hc n))
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hq
    have hh (n : ℕ) : ‖u n‖ ≤ ‖u 0‖ + C*n*((n:ℝ)+1)^m := by
      induction n with
      | zero => simp
      | succ n hn =>
        rw [Nat.cast_add,Nat.cast_one]
        refine (hs n).trans ((add_le_add hn le_rfl).trans ?_)
        have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (le_add_of_nonneg_right zero_le_one : (n:ℝ)+1 ≤ n+1+1) m)
          (by positivity : 0 ≤ C*((n:ℝ)+1))
        linarith only [hm]
    refine ⟨‖u 0‖+C,by positivity,fun n => (hh n).trans ?_⟩
    rw [add_mul]
    refine add_le_add (le_mul_of_one_le_right (norm_nonneg _)
      (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)))) ?_
    rw [pow_succ',←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hC) (by positivity)

theorem Order.negligible (h : Order q m u) (hq : |q| ≤ 1) {b c : ℝ}
    (hb : 1 < b) (hc : 0 < c) :
    Tendsto (fun n : ℕ => ‖u n‖ / (b^n)^c) atTop (𝓝 0) := by
  obtain ⟨C,hC,h₁⟩ := h.polynomial_bound hq
  have hd := Real.one_lt_rpow hb hc
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt m hd).const_mul (C*2^m)
  rw [mul_zero] at ht
  have hp := zero_lt_one.trans hb
  refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ ht
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [←Real.rpow_natCast_mul hp.le,←Real.rpow_mul_natCast hp.le,
    mul_comm (n:ℝ) c,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+1)
    (show (n:ℝ)+1 ≤ 2*n by linarith only [hn']) m
  rw [mul_pow] at he
  rw [mul_assoc]
  exact (h₁ n).trans (mul_le_mul_of_nonneg_left he hC)

end UniqueCFT.Rigidity.Ward
end
