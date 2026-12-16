module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! A square-averaging inequality adapted to the two log-radius labels.
An absolute oscillation bound on almost every coordinate slice suffices.
No continuity across slices, or factorization of the test density, is
required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Set Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The reference expectation and a reweighted expectation differ by at
most the density bound times the mean absolute deviation. -/
theorem weighted_mean_gap {A χ : Ω → ℝ} {B : ℝ}
    (ha : Integrable A μ) (hc : Integrable χ μ) (hn : (∫ z, χ z ∂μ) = 1)
    (hb : ∀ᵐ z ∂μ, |χ z| ≤ B) :
    |(∫ z, χ z * A z ∂μ) - (∫ z, A z ∂μ)| ≤
      B * ∫ z, |A z - (∫ w, A w ∂μ)| ∂μ := by
  let m := ∫ w, A w ∂μ
  have hχ : ∀ᵐ z ∂μ, ‖χ z‖ ≤ B := by simpa only [Real.norm_eq_abs] using hb
  have hw := ha.bdd_mul hc.aestronglyMeasurable hχ
  have hi : Integrable (fun z => |A z - m|) μ := (ha.sub (integrable_const m)).abs
  have he := abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg (χ z * A z - χ z * m))
      (hi.const_mul B) (by
        filter_upwards [hb] with z hz
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)))
  rw [integral_sub hw (hc.mul_const _), integral_mul_const, hn, one_mul,
    integral_const_mul] at he
  exact he

section Square

variable {ν : Measure ℝ} {a b B : ℝ}
  {A χ : ℝ × ℝ → ℝ} {X Y : ℝ → ℝ}

/-- Oscillation bounds along almost every line of the square. X is
indexed by the second label and Y by the first label. -/
structure SquareVariation (ν : Measure ℝ) (A : ℝ × ℝ → ℝ) (X Y : ℝ → ℝ) (a b : ℝ) : Prop where
  support : ∀ᵐ z ∂ν, z ∈ Icc a b
  integrable : Integrable A (ν.prod ν)
  first : Integrable X ν
  second : Integrable Y ν
  horizontal : ∀ᵐ y ∂ν, ∀ x ∈ Icc a b, ∀ u ∈ Icc a b, |A (x, y) - A (u, y)| ≤ X y
  vertical : ∀ᵐ u ∂ν, ∀ y ∈ Icc a b, ∀ v ∈ Icc a b, |A (u, y) - A (u, v)| ≤ Y u

/-- Join two independent points by first changing the first coordinate
and then the second. -/
theorem SquareVariation.pair (h : SquareVariation ν A X Y a b) :
    ∀ᵐ z ∂ν.prod ν, ∀ᵐ w ∂ν.prod ν, |A z - A w| ≤ X z.2 + Y w.1 := by
  have h₁ : ∀ᵐ z : ℝ × ℝ ∂ν.prod ν, z.1 ∈ Icc a b :=
    Measure.quasiMeasurePreserving_fst.ae h.support
  have h₂ : ∀ᵐ z : ℝ × ℝ ∂ν.prod ν, z.2 ∈ Icc a b :=
    Measure.quasiMeasurePreserving_snd.ae h.support
  filter_upwards [h₁, h₂, Measure.quasiMeasurePreserving_snd.ae h.horizontal] with z hx hy hX
  filter_upwards [h₁, h₂, Measure.quasiMeasurePreserving_fst.ae h.vertical] with w hu hv hY
  exact (abs_sub_le _ (A (w.1, z.2)) _).trans
    (add_le_add (hX z.1 hx w.1 hu) (hY z.2 hy w.2 hv))

variable [IsProbabilityMeasure ν]

/-- The mean absolute deviation on the square is bounded by the sum
of the two mean line oscillations. -/
theorem SquareVariation.deviation (h : SquareVariation ν A X Y a b) :
    (∫ z, |A z - (∫ w, A w ∂ν.prod ν)| ∂ν.prod ν) ≤
      (∫ y, X y ∂ν) + (∫ x, Y x ∂ν) := by
  have hpoint : ∀ᵐ z ∂ν.prod ν,
      |A z - (∫ w, A w ∂ν.prod ν)| ≤ X z.2 + ∫ x, Y x ∂ν := by
    filter_upwards [h.pair] with z hz
    have hw : Integrable (fun w : ℝ × ℝ => X z.2 + Y w.1) (ν.prod ν) :=
      (integrable_const _).add (h.second.comp_fst ν)
    have he := abs_integral_le_integral_abs.trans
      (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hw hz)
    rw [integral_sub (integrable_const _) h.integrable,
      integral_add (integrable_const _) (h.second.comp_fst ν), integral_fun_fst] at he
    simpa using he
  have hc : Integrable (fun _ : ℝ × ℝ => ∫ x, Y x ∂ν) (ν.prod ν) := integrable_const _
  have hle := integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    ((h.first.comp_snd ν).add hc) hpoint
  simp only [Pi.add_apply] at hle
  rw [integral_add (h.first.comp_snd ν) hc, integral_fun_snd] at hle
  simpa using hle

/-- A possibly non-product, bounded density on the square. -/
theorem SquareVariation.weighted (h : SquareVariation ν A X Y a b)
    (hB : 0 ≤ B) (hc : Integrable χ (ν.prod ν)) (hn : (∫ z, χ z ∂ν.prod ν) = 1)
    (hb : ∀ᵐ z ∂ν.prod ν, |χ z| ≤ B) :
    |(∫ z, χ z * A z ∂ν.prod ν) - (∫ z, A z ∂ν.prod ν)| ≤
      B * ((∫ y, X y ∂ν) + (∫ x, Y x ∂ν)) :=
  (weighted_mean_gap h.integrable hc hn hb).trans
    (mul_le_mul_of_nonneg_left h.deviation hB)

end Square
end UniqueCFT.Selection
end
