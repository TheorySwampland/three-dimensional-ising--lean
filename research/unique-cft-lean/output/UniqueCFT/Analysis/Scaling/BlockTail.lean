module

public import UniqueCFT.Analysis.Scaling.Decay
public import Mathlib.Data.Nat.Sqrt

/-! Two elementary transfers for iterated block derivatives. A change
of gain invisible in the quotient stays invisible at every step.
An exponential radius tail at the square-root cutoff dominates any
fixed exponential growth in the number of steps. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Scaling

open Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A A₀ : E →L[ℝ] E} {q : E →L[ℝ] F}
    {b : ℕ} {B γ : ℝ}

theorem power_eq (hq : ∀ x, q x = 0 → q (A x) = 0)
    (he : ∀ x, q (A x) = q (A₀ x)) (n : ℕ) (x : E) :
    q ((A^n) x) = q ((A₀^n) x) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]
  | succ n ih =>
    have hv := hq ((A^n) x - (A₀^n) x) (by rw [map_sub,ih,sub_self])
    rw [map_sub,map_sub,sub_eq_zero] at hv
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,hv,he]

theorem linear_le_sqrt_power (hb : 1 < b) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, k*n ≤ Nat.sqrt (b^n) := by
  have hu : 1 < (b:ℝ) := by exact_mod_cast hb
  have hp := zero_lt_one.trans hu
  have hg : ‖(b:ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    exact inv_lt_one_of_one_lt₀ hu
  have ht := ((summable_pow_mul_geometric_of_norm_lt_one 2 hg).tendsto_atTop_zero).const_mul
    ((k:ℝ)^2)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const zero_lt_one] with n hn
  change (k:ℝ)^2 * ((n:ℝ)^2 * (b:ℝ)⁻¹^n) ≤ 1 at hn
  rw [← mul_assoc,← mul_pow,inv_pow,← div_eq_mul_inv,div_le_one (pow_pos hp n)] at hn
  exact Nat.le_sqrt'.mpr (by exact_mod_cast hn)

theorem tendsto_block_tail (hb : 1 < b) (hB : 0 ≤ B) (hγ : 0 ≤ γ) (hγ' : γ < 1)
    (C : ℝ) :
    Tendsto (fun n : ℕ => C * B^n * γ^(Nat.sqrt (b^n))) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hγ hγ').const_mul B
  rw [mul_zero] at ht
  obtain ⟨k,hk⟩ := (ht.eventually_lt_const zero_lt_one).exists
  have hp : Tendsto (fun n : ℕ => B^n * γ^(Nat.sqrt (b^n))) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => mul_nonneg (pow_nonneg hB _) (pow_nonneg hγ _)) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hB (pow_nonneg hγ _)) hk)
    filter_upwards [linear_le_sqrt_power hb k] with n hn
    rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hγ hγ'.le hn) (pow_nonneg hB n)
  simpa only [mul_zero,mul_assoc] using hp.const_mul C

end UniqueCFT.Scaling
end
