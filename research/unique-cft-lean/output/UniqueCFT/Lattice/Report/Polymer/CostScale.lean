module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A coarse walk has length bounded by a constant plus thirty
times its fine length divided by the block ratio. After paying for
a linear number of contacts the resulting weight is controlled by
any prescribed exponential weight greater than one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open Filter
open scoped Topology

variable {r t q : ℝ} {n : ℕ}

theorem compressed_power (hq : 1 ≤ q) (ht : 1 < t) (hn : 0 < n)
    (he : q^30 ≤ t^n) (l : ℕ) :
    q^(3*(8+(10*l)/n)+8) ≤ q^32 * t^l := by
  have hp := zero_lt_one.trans ht
  have hx : 3*((10*l)/n)*n ≤ 30*l := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 3 (Nat.div_mul_le_self (10*l) n)).trans_eq (by ring)
  rw [show 3*(8+(10*l)/n)+8 = 32+3*((10*l)/n) by omega,pow_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans hq) _)
  apply le_of_pow_le_pow_left₀ hn.ne' (pow_nonneg hp.le _)
  rw [← pow_mul,← pow_mul,Nat.mul_comm l n,pow_mul t]
  exact (pow_le_pow_right₀ hq hx).trans (by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hq) _) he l)

theorem weighted_length (hr : 1 < r) (hq : 1 ≤ q) :
    ∃ B > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ l : ℕ,
      (l:ℝ) * q^(3*(8+(10*l)/n)+8) ≤ B * r^l := by
  obtain ⟨t,ht,htr⟩ := exists_between hr
  have hp := zero_lt_one.trans ht
  have hr' := hp.trans htr
  have hq' := zero_lt_one.trans_le hq
  let f := fun l : ℕ => (l:ℝ)*(t/r)^l
  have hs : Summable f := by
    simpa only [f,pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖t/r‖ < 1 by rwa [Real.norm_eq_abs,abs_of_pos (by positivity),div_lt_one hr'])
  have hf (l : ℕ) : 0 ≤ f l := by unfold f; positivity
  have hu : 0 ≤ ∑' l, f l := tsum_nonneg hf
  refine ⟨q^32*(1+∑' l, f l),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_pow_atTop_atTop_of_one_lt ht).eventually_ge_atTop (q^30)] with n hn hq₀ l
  have hl := (hs.le_tsum l (fun _ _ => hf _)).trans (le_add_of_nonneg_left zero_le_one)
  refine (mul_le_mul_of_nonneg_left (compressed_power hq ht hn hq₀ l)
    (Nat.cast_nonneg l)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl
    (pow_nonneg hq'.le 32)) (pow_nonneg hr'.le l))
  unfold f
  rw [div_pow]
  field_simp

end UniqueCFT.Report.Polymer
end
