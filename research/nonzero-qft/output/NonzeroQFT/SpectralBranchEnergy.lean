module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The exponential decay rate of a positive Laplace transform is a lower energy bound. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NonzeroQFT

/-- Integrability of the Laplace kernel at nonnegative times for finite, nonnegative-energy
spectral measures. The spectral variable may itself be a subtype. -/
theorem integrable_laplaceKernel_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : FiniteMeasure Ω) {energy : Ω → ℝ} (henergy : Measurable energy)
    (hpos : ∀ᵐ x ∂μ.toMeasure, 0 ≤ energy x) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x => Real.exp (-t * energy x)) μ.toMeasure := by
  apply (integrable_const (1 : ℝ)).mono' (Real.measurable_exp.comp
    (measurable_const.mul henergy)).aestronglyMeasurable
  filter_upwards [hpos] with x hx
  change ‖Real.exp (-t * energy x)‖ ≤ 1
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hx

private theorem zero_measure_sublevel_of_laplace_decay
    {Ω : Type*} [MeasurableSpace Ω] (μ : FiniteMeasure Ω)
    {energy : Ω → ℝ} (henergy : Measurable energy) {m K : ℝ}
    (hint : ∀ t : ℝ, 0 ≤ t → Integrable (fun x => Real.exp (-t * energy x)) μ.toMeasure)
    (hdecay : ∀ t : ℝ, 0 ≤ t →
      (∫ x, Real.exp (-t * energy x) ∂μ.toMeasure) ≤ K * Real.exp (-m * t))
    {a : ℝ} (ha : a < m) :
    μ.toMeasure {x | energy x ≤ a} = 0 := by
  let s := {x | energy x ≤ a}
  have hs : MeasurableSet s := measurableSet_le henergy measurable_const
  have hconst : Tendsto (fun _ : ℝ => μ.toMeasure.real s) atTop (𝓝 (μ.toMeasure.real s)) :=
    tendsto_const_nhds
  have hlim : Tendsto (fun t : ℝ => K * Real.exp ((a - m) * t)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply, id_eq] using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr ha)))
  have hle : (fun _ : ℝ => μ.toMeasure.real s) ≤ᶠ[atTop]
      (fun t : ℝ => K * Real.exp ((a - m) * t)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hsmall : Real.exp (-a * t) * μ.toMeasure.real s ≤ K * Real.exp (-m * t) := by
      calc
        _ = ∫ x in s, Real.exp (-a * t) ∂μ.toMeasure := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in s, Real.exp (-t * energy x) ∂μ.toMeasure := by
          apply integral_mono_ae (integrable_const _) (hint t ht).integrableOn
          filter_upwards [ae_restrict_mem (μ := μ.toMeasure) hs] with x hx
          change energy x ≤ a at hx
          apply Real.exp_le_exp.mpr
          nlinarith [mul_le_mul_of_nonneg_left hx ht]
        _ ≤ ∫ x, Real.exp (-t * energy x) ∂μ.toMeasure :=
          setIntegral_le_integral (hint t ht) (ae_of_all _ fun _ => Real.exp_nonneg _)
        _ ≤ _ := hdecay t ht
    have hprod := mul_le_mul_of_nonneg_left hsmall (Real.exp_nonneg (a * t))
    rw [← mul_assoc, ← Real.exp_add, show a * t + -a * t = 0 by ring, Real.exp_zero,
      one_mul, mul_left_comm, ← Real.exp_add, show a * t + -m * t = (a - m) * t by ring] at hprod
    exact hprod
  exact (measureReal_eq_zero_iff (μ := μ.toMeasure) (s := s)).mp
    (le_antisymm (le_of_tendsto_of_tendsto hconst hlim hle)
    ENNReal.toReal_nonneg)

/-- Positive mass below (m) would force slower decay than (e^{-mt}). -/
theorem ae_energy_ge_of_laplace_decay {Ω : Type*} [MeasurableSpace Ω]
    (μ : FiniteMeasure Ω) {energy : Ω → ℝ} (henergy : Measurable energy) {m K : ℝ}
    (hint : ∀ t : ℝ, 0 ≤ t → Integrable (fun x => Real.exp (-t * energy x)) μ.toMeasure)
    (hdecay : ∀ t : ℝ, 0 ≤ t →
      (∫ x, Real.exp (-t * energy x) ∂μ.toMeasure) ≤ K * Real.exp (-m * t)) :
    ∀ᵐ x ∂μ.toMeasure, m ≤ energy x := by
  have hcuts : ∀ᵐ x ∂μ.toMeasure, ∀ a : ℚ, (a : ℝ) < m → (a : ℝ) < energy x := by
    rw [ae_all_iff]
    intro a
    by_cases ha : (a : ℝ) < m
    · rw [ae_iff]
      simpa only [ha, true_implies, not_lt] using
        zero_measure_sublevel_of_laplace_decay μ henergy hint hdecay ha
    · exact ae_of_all _ fun _ ha' => (ha ha').elim
  filter_upwards [hcuts] with x hx
  by_contra hnot
  obtain ⟨a, hxa, ham⟩ := exists_rat_btwn (lt_of_not_ge hnot)
  exact (not_lt_of_ge hxa.le) (hx a ham)

/-- For real spectral measures the lower energy bound holds on the topological support. -/
theorem support_Ici_of_laplace_decay (μ : FiniteMeasure ℝ) {m K : ℝ}
    (hpos : ∀ᵐ E ∂μ.toMeasure, 0 ≤ E)
    (hdecay : ∀ t : ℝ, 0 ≤ t →
      (∫ E : ℝ, Real.exp (-t * E) ∂μ.toMeasure) ≤ K * Real.exp (-m * t)) :
    μ.toMeasure.support ⊆ Ici m :=
  μ.toMeasure.support_subset_of_isClosed isClosed_Ici
    (ae_energy_ge_of_laplace_decay μ measurable_id
      (fun _ => integrable_laplaceKernel_of_nonneg μ measurable_id hpos) hdecay)

end NonzeroQFT
