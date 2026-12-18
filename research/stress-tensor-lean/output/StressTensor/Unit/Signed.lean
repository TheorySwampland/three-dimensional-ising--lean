module

public import StressTensor.Unit.Probe
import UniqueCFT.Analysis.Quadrature.ResidueCauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Signed calibration. The real doubling intervals force the sign to
stabilize, even if neither the shell units nor their measured ratios
are prescribed to have a fixed sign in advance. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter
open scoped Topology

structure FixedSigned (c L : ℝ → ℝ) (τ ℓ : ℝ) : Prop where
  nonzero : ℓ ≠ 0
  scale : Tendsto L atTop (𝓝 ℓ)
  coefficient : Tendsto c atTop (𝓝 (-1 / ℓ))
  rate : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop, |c R - -1 / ℓ| ≤ C * R ^ (-τ)

variable {c L Z : ℝ → ℝ} {A : ℝ → ℝ → ℝ} {τ C a M N ℓ : ℝ}

theorem FixedSigned.positive (h : FixedSigned c L τ ℓ) (hp : 0 < ℓ) : Fixed c L τ ℓ :=
  ⟨hp, h.scale, h.coefficient, h.rate⟩

/-- Apply the logarithmic argument to the modulus first. The resulting
positive lower bound then makes the signed coefficient itself Cauchy,
including on intervals whose endpoints could have had different signs. -/
theorem signed_of_increment (hτ : 0 < τ) (hC : 0 ≤ C)
    (hprod : Tendsto (fun R => c R * L R) atTop (𝓝 (-1)))
    (hstep : ∀ᶠ R in atTop, ∀ S, R ≤ S → S ≤ 2 * R →
      |c S - c R| * |L R| ≤ C * R ^ (-τ)) :
    ∃ ℓ, FixedSigned c L τ ℓ := by
  have hL : ∀ᶠ R in atTop, 0 < |L R| := by
    filter_upwards [hprod.eventually_ne (by norm_num : (-1 : ℝ) ≠ 0)] with R hR
    exact abs_pos.mpr (right_ne_zero_of_mul hR)
  have hp : Tendsto (fun R => -|c R| * |L R|) atTop (𝓝 (-1)) := by
    simpa only [abs_mul, abs_neg, abs_one, neg_mul] using hprod.abs.neg
  have hs : ∀ᶠ R in atTop, ∀ S, R ≤ S → S ≤ 2 * R →
      abs (-|c S| - -|c R|) * |L R| ≤ C * R ^ (-τ) := by
    filter_upwards [hstep] with R hR S ht hu
    rw [neg_sub_neg, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_right (abs_abs_sub_abs_le_abs_sub _ _) (abs_nonneg _)).trans
      (hR S ht hu)
  obtain ⟨b,hb⟩ := fixed_of_increment (L := fun R => |L R|) (c := fun R => -|c R|)
    hτ hC hL hp hs
  have hb' := half_pos hb.positive
  have hu : ∀ᶠ R : ℝ in atTop, 0 < R ∧ ∀ S : ℝ, R ≤ S → S ≤ 2 * R →
      ‖c S - c R‖ ≤ (C / (b/2)) * R ^ (-τ) := by
    filter_upwards [eventually_gt_atTop 0, hstep,
      hb.scale.eventually_const_le (half_lt_self hb.positive)] with R hr hR hl
    refine ⟨hr, fun S ht hv => ?_⟩
    rw [Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ hb']
    exact (mul_le_mul_of_nonneg_left hl (abs_nonneg _)).trans (hR S ht hv)
  obtain ⟨s, h⟩ := eventually_atTop.mp hu
  obtain ⟨q, D, hd, he⟩ := UniqueCFT.Rigidity.Quadrature.limit_of_double
    (F := c) (h s le_rfl).1 (div_nonneg hC hb'.le) hτ (fun x y hx => (h x hx).2 y)
  have hq : Tendsto c atTop (𝓝 q) := by
    have ht : Tendsto (fun R : ℝ => D * R ^ (-τ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop hτ).const_mul D
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => dist_nonneg) ?_ ht)
    filter_upwards [eventually_ge_atTop s] with R hr
    rw [dist_eq_norm]
    exact he R hr
  have hn : q ≠ 0 := by
    have heq := tendsto_nhds_unique hq.abs.neg hb.coefficient
    intro hz
    rw [hz, abs_zero, neg_zero] at heq
    exact (div_ne_zero (by norm_num : (-1 : ℝ) ≠ 0) hb.positive.ne') heq.symm
  have hi : (-1 : ℝ) / (-1 / q) = q := by field_simp
  refine ⟨-1/q, div_ne_zero (by norm_num) hn, ?_, ?_, ?_⟩
  · refine (hprod.div hq hn).congr' ?_
    filter_upwards [hq.eventually_ne hn] with R hr
    exact mul_div_cancel_left₀ _ hr
  · rw [hi]
    exact hq
  rw [hi]
  exact ⟨D, hd, (eventually_ge_atTop s).mono fun R hr => by
    simpa only [Real.norm_eq_abs] using he R hr⟩

theorem Comparison.signed_of_probe (h : Comparison A Z c τ M N) (hτ : 0 < τ)
    (ha : a ≠ 0) (hx : Tendsto (fun R => A R R) atTop (𝓝 a))
    (hy : Tendsto (fun R => Z R / L R) atTop (𝓝 (-a))) :
    ∃ ℓ, FixedSigned c L τ ℓ := by
  have ht := hy.abs
  rw [abs_neg] at ht
  have hb : ∀ᶠ R in atTop, |a| / 2 * |L R| ≤ ‖Z R‖ := by
    filter_upwards [ht.eventually_const_le (half_lt_self (abs_pos.mpr ha))] with R he
    rw [abs_div] at he
    rw [Real.norm_eq_abs]
    by_cases hr : L R = 0
    · simp [hr]
    exact (le_div_iff₀ (abs_pos.mpr hr)).mp he
  exact signed_of_increment hτ (div_nonneg
    (add_nonneg h.change_nonneg (mul_nonneg (by norm_num) h.error_nonneg)) (by positivity))
    (h.product_of_readout hτ ha hx hy) (h.increment (half_pos (abs_pos.mpr ha)) hb)

end StressTensor.Unit
end
