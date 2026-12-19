module

public import StressTensor.IsingIII.Score.Gaussian.Pair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At each fixed exponential parameter the centered average eventually
has exponential moment at most two. The threshold for the number of
windows does not depend on the probability space. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score

open Filter MeasureTheory
open scoped Topology

private theorem exp_split {C : ℝ} (hC : 0 < C) (t x : ℝ) :
    Real.exp (t * |x|) ≤ 1 + C * t ^ 2 * x ^ 2 +
      (4 * C)⁻¹ * Real.exp (2 * t * |x|) := by
  let u := t * |x|
  have hu : Real.exp u ≤ 1 + u * Real.exp u := by
    have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos u).ne'] at hh
    linarith only [hh]
  have hq : u * Real.exp u ≤ C * u ^ 2 + (4 * C)⁻¹ * (Real.exp u) ^ 2 := by
    field_simp
    nlinarith only [sq_nonneg (2 * C * u - Real.exp u)]
  have he : Real.exp (2 * t * |x|) = (Real.exp u) ^ 2 := by
    rw [mul_assoc, two_mul, Real.exp_add, sq]
  have hv : u ^ 2 = t ^ 2 * x ^ 2 := by rw [show u = t * |x| from rfl, mul_pow, sq_abs]
  rw [he, mul_assoc C, ← hv]
  exact hu.trans ((add_le_add_right hq 1).trans_eq (add_assoc 1 _ _).symm)

/-- Shrink a uniform exponential moment bound to two using the small
second moment. This argument is quantitative and uses only real integrals. -/
theorem small_exp_of_square {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {P : Ω → ℝ} (hm : Measurable P) {C t : ℝ}
    (hC : 0 < C) (ht : 0 < t) (hi : Integrable (fun ω => P ω ^ 2) ρ)
    (hs : C * t ^ 2 * (∫ ω, P ω ^ 2 ∂ρ) ≤ 1 / 2)
    (he : Integrable (fun ω => Real.exp (2 * t * |P ω|)) ρ)
    (hb : (∫ ω, Real.exp (2 * t * |P ω|) ∂ρ) ≤ C) :
    Integrable (fun ω => Real.exp (t * |P ω|)) ρ ∧
      (∫ ω, Real.exp (t * |P ω|) ∂ρ) ≤ 2 := by
  have hj : Integrable (fun ω => Real.exp (t * |P ω|)) ρ := by
    refine he.mono' (measurable_const.mul hm.abs).exp.aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  refine ⟨hj, ?_⟩
  have h₀ := integrable_const (μ := ρ) (1 : ℝ)
  have h₁ := hi.const_mul (C * t ^ 2)
  have h₂ := he.const_mul (4 * C)⁻¹
  have h := integral_mono hj ((h₀.add h₁).add h₂) (fun ω => exp_split hC t (P ω))
  rw [integral_add' (h₀.add h₁) h₂, integral_add' h₀ h₁, integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_const_mul] at h
  have hc : (4 * C)⁻¹ * (∫ ω, Real.exp (2 * t * |P ω|) ∂ρ) ≤ (1 : ℝ) / 4 := by
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (4 * C)⁻¹)).trans_eq ?_
    field_simp
  linarith only [h, hs, hc]

/-- Uniform smallness in the exponential norm, and integrability for
each individual product, at sufficiently large fixed family size. -/
theorem average_exponential (B t : ℝ) (hB : 0 < B) (ht : 0 < t) :
    ∀ᶠ m : ℕ in atTop, ∀ {Ω : Type} [MeasurableSpace Ω]
      (ρ : Measure Ω) [IsProbabilityMeasure ρ] (X Y : Fin m → Ω → ℝ),
      Controlled ρ X Y B →
      Integrable (fun ω => Real.exp (t * |average ρ X Y ω|)) ρ ∧
      (∫ ω, Real.exp (t * |average ρ X Y ω|) ∂ρ) ≤ 2 ∧
      ∀ i, ∃ r : ℝ, 0 < r ∧ Integrable (fun ω => Real.exp (r * |X i ω * Y i ω|)) ρ := by
  obtain ⟨C, hC, hg⟩ := gaussian_pair B (2 * t) hB (by positivity)
  have he : Tendsto (fun m : ℕ => C * t ^ 2 * (B / m)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_div_atTop_nhds_zero_nat B).const_mul (C * t ^ 2)
  filter_upwards [hg, he.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with m hgm hm
  intro Ω _ ρ _ X Y h
  have hmeas : Measurable (average ρ X Y) :=
    measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
      ((h.measurable_left i).mul (h.measurable_right i)).sub measurable_const)
  obtain ⟨hi, hb, hp⟩ := hgm ρ X Y h
  have hs := (mul_le_mul_of_nonneg_left h.small (by positivity : 0 ≤ C * t ^ 2)).trans hm
  obtain ⟨hi', hb'⟩ := small_exp_of_square hmeas hC ht h.square hs hi hb
  exact ⟨hi', hb', hp⟩

end StressTensor.IsingIII.Score
end
