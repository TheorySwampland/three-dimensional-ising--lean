module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Quantitative moment estimates from a single exponential bound.
The filter statement allows the measure to vary with the index. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score

open Filter MeasureTheory
open scoped Topology

private theorem power_bound {x p t : ℝ} (hx : 0 ≤ x) (hp : 1 ≤ p) (ht : 0 < t) :
    x ^ p ≤ p ^ p / t ^ p * Real.exp (t * x) := by
  have hp' : 0 < p := one_pos.trans_le hp
  have h : (t * x / p) ^ p ≤ Real.exp (t * x / p) ^ p :=
    Real.rpow_le_rpow (by positivity)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) hp'.le
  rw [← Real.exp_mul, div_mul_cancel₀ _ hp'.ne', Real.div_rpow (by positivity) hp'.le,
    Real.mul_rpow ht.le hx] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos ht _), mul_comm]
  exact ((div_le_iff₀ (Real.rpow_pos_of_pos hp' _)).mp h).trans_eq (mul_comm _ _)

section

variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} {P : Ω → ℝ} {p t : ℝ}

/-- The exponential of the absolute value alone gives measurability of
the absolute power, even if the sign is not known to be measurable. -/
theorem integrable_power_of_exponential (hp : 1 ≤ p) (ht : 0 < t)
    (hi : Integrable (fun ω => Real.exp (t * |P ω|)) ρ) :
    Integrable (fun ω => |P ω| ^ p) ρ := by
  have hm : AEMeasurable (fun ω => |P ω|) ρ := by
    refine (hi.aemeasurable.log.const_mul t⁻¹).congr (.of_forall fun ω => ?_)
    simp only [Real.log_exp, inv_mul_cancel_left₀ ht.ne']
  refine (hi.const_mul (p ^ p / t ^ p)).mono' (hm.pow_const p).aestronglyMeasurable
    (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
  exact power_bound (abs_nonneg _) hp ht

/-- A single exponential moment bounded by two suffices. The constant
depends only on the requested real power. -/
theorem power_le_of_exponential (hp : 1 ≤ p) (ht : 0 < t)
    (hi : Integrable (fun ω => Real.exp (t * |P ω|)) ρ)
    (he : (∫ ω, Real.exp (t * |P ω|) ∂ρ) ≤ 2) :
    (∫ ω, |P ω| ^ p ∂ρ) ≤ 2 * p ^ p / t ^ p := by
  have h := integral_mono (integrable_power_of_exponential hp ht hi)
    (hi.const_mul (p ^ p / t ^ p)) (fun ω => power_bound (abs_nonneg (P ω)) hp ht)
  rw [integral_const_mul] at h
  have hp' : 0 < p := one_pos.trans_le hp
  exact h.trans ((mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ p ^ p / t ^ p)).trans_eq
    (by ring))

end

/-- The index threshold may depend on the exponential parameter. Choosing
that parameter first yields convergence of every fixed absolute power. -/
theorem power_tendsto_zero_of_exponential {ι Ω : Type} [MeasurableSpace Ω] {l : Filter ι}
    {ρ : ι → Measure Ω} {P : ι → Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (h : ∀ t : ℝ, 0 < t → ∀ᶠ i in l,
      Integrable (fun ω => Real.exp (t * |P i ω|)) (ρ i) ∧
      (∫ ω, Real.exp (t * |P i ω|) ∂ρ i) ≤ 2) :
    Tendsto (fun i => ∫ ω, |P i ω| ^ p ∂ρ i) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨t, ht⟩ := exists_gt (max 1 (2 * p ^ p / ε))
  obtain ⟨ht₁, ht₂⟩ := max_lt_iff.mp ht
  have ht' : 0 < t := one_pos.trans ht₁
  have hb : 2 * p ^ p / t ^ p < ε := by
    rw [div_lt_iff₀ (Real.rpow_pos_of_pos ht' _), mul_comm ε, ← div_lt_iff₀ hε]
    exact ht₂.trans_le (Real.self_le_rpow_of_one_le ht₁.le hp)
  filter_upwards [h t ht'] with i hi
  have hn : 0 ≤ ∫ ω, |P i ω| ^ p ∂ρ i :=
    integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  exact (power_le_of_exponential hp ht' hi.1 hi.2).trans_lt hb

end StressTensor.IsingIII.Score
end
