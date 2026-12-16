module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! An exponential comparison of two families of readings determines
their directional derivatives even when a second-order cost grows
polynomially with the truncation index. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.NormalFamily

open Filter
open scoped Topology

variable {τ ρ C A B : ℝ}

theorem cost_limit (hρ : 0 < ρ) (hr : ρ < 1) :
    Tendsto (fun j : ℕ => (8*(j:ℝ)+2)^6 * ρ^j) atTop (𝓝 0) := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 6 hρ.le hr).const_mul ((10:ℝ)^6)
  rw [mul_zero] at ht
  refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ ht
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (show 8*(j:ℝ)+2 ≤ 10*j by linarith only [hj']) 6) (pow_nonneg hρ.le _)

theorem approach {f g : ℕ → ℝ} (hτ : 0 ≤ τ) (ht : τ < 1)
    (h : ∀ ρ : ℝ, τ < ρ → ρ < 1 → ∀ᶠ j : ℕ in atTop,
      |ρ^j*(f j - g j)| ≤ 2*C*τ^j + A*(ρ^j)^2 + B*(8*(j:ℝ)+2)^6*(ρ^j)^2) :
    Tendsto (fun j => f j - g j) atTop (𝓝 0) := by
  obtain ⟨ρ,hρ,hr⟩ := exists_between ht
  have hp := hτ.trans_lt hρ
  have hq := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hτ hp.le)
    ((div_lt_one hp).mpr hρ)
  have hu := ((hq.const_mul (2*C)).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hr).const_mul A)).add
      ((cost_limit hp hr).const_mul B)
  simp only [mul_zero,add_zero] at hu
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hu
  filter_upwards [h ρ hρ hr] with j hj
  rw [abs_mul,abs_of_pos (pow_pos hp j)] at hj
  rw [Real.norm_eq_abs]
  apply le_of_mul_le_mul_left _ (pow_pos hp j)
  refine hj.trans_eq ?_
  rw [div_pow]
  have he := mul_div_cancel₀ (τ^j) (pow_pos hp j).ne'
  linear_combination -2*C*he

theorem scalar_difference {f g x y u v t a b c : ℝ}
    (hf : |x-f-t*u| ≤ a) (hg : |y-g-t*v| ≤ b)
    (h₀ : |f-g| ≤ c) (h₁ : |x-y| ≤ c) :
    |t*(u-v)| ≤ 2*c + a + b := by
  rw [abs_le] at hf hg h₀ h₁ ⊢
  constructor <;> linarith only [hf.1,hf.2,hg.1,hg.2,h₀.1,h₀.2,h₁.1,h₁.2]

end UniqueCFT.NormalFamily
end
