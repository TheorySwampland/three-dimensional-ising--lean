module

public import UniqueCFT.Selection.PotentialSquare
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith

/-! Uniform log-radius labels and the one-dimensional estimate used on
almost every coordinate slice. The slope inequality and the agreement
with a measurable partial derivative are only needed almost everywhere. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set
open scoped Interval ENNReal

/-- Normalized Lebesgue measure for one log-radius label. -/
def uniformLabel (a b : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Icc a b)

variable {a b r : ℝ} {f g : ℝ → ℝ}

theorem uniformLabel.probability (hab : a < b) : IsProbabilityMeasure (uniformLabel a b) := by
  constructor
  rw [uniformLabel, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' ENNReal.ofReal_ne_top

theorem uniformLabel.ae_iff {p : ℝ → Prop} :
    (∀ᵐ x ∂uniformLabel a b, p x) ↔ ∀ᵐ x ∂volume.restrict (Icc a b), p x :=
  ⟨fun h => h.filter_mono (Measure.absolutelyContinuous_smul
    (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)).ae_le,
    fun h => h.filter_mono Measure.smul_absolutelyContinuous.ae_le⟩

theorem uniformLabel.support (a b : ℝ) : ∀ᵐ x ∂uniformLabel a b, x ∈ Icc a b :=
  uniformLabel.ae_iff.mpr (ae_restrict_mem measurableSet_Icc)

theorem uniformLabel.integral (hab : a < b) (g : ℝ → ℝ) :
    (b - a) * (∫ x, g x ∂uniformLabel a b) = ∫ x in a..b, g x := by
  rw [uniformLabel, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal
    (sub_nonneg.mpr hab.le), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hab).ne',
    one_mul, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab.le]

/-- An absolutely continuous line, its partial derivative and its
one-sided lower estimate. -/
structure SliceSlope (f g : ℝ → ℝ) (a b r : ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval f a b
  derivative : ∀ᵐ x ∂uniformLabel a b, g x = deriv f x
  lower : ∀ᵐ x ∂uniformLabel a b, -r ≤ g x

/-- Integrating the almost everywhere bound on a closed subinterval. -/
theorem SliceSlope.loss (h : SliceSlope f g a b r) (hab : a < b)
    {x y : ℝ} (hx : a ≤ x) (hy : y ≤ b) (hxy : x ≤ y) :
    f x ≤ f y + r * (y - x) := by
  have hs : Icc x y ⊆ Icc a b := Icc_subset_Icc hx hy
  have hsub : AbsolutelyContinuousOnInterval f x y := h.ac.mono (by
    rw [uIcc_of_le hxy, uIcc_of_le hab.le]
    exact hs)
  have hl : ∀ᵐ u ∂uniformLabel a b, -r ≤ deriv f u := by
    filter_upwards [h.derivative, h.lower] with u hu hu'
    exact hu'.trans_eq hu
  have he := intervalIntegral.integral_mono_ae_restrict hxy
    (intervalIntegrable_const (c := -r)) hsub.intervalIntegrable_deriv
    (ae_restrict_of_ae_restrict_of_subset hs (uniformLabel.ae_iff.mp hl))
  rw [intervalIntegral.integral_const, smul_eq_mul, hsub.integral_deriv_eq_sub] at he
  linarith only [he]

/-- The oscillation on a line is bounded by the integral of its signed
derivative and twice the allowed loss. -/
theorem SliceSlope.oscillation (h : SliceSlope f g a b r) (hab : a < b) (hr : 0 ≤ r)
    (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc a b) :
    |f x - f y| ≤ (b - a) * ((∫ u, g u ∂uniformLabel a b) + 2 * r) := by
  rw [mul_add, integral_congr_ae h.derivative, uniformLabel.integral hab, h.ac.integral_deriv_eq_sub]
  have hbound (u : ℝ) (hu : u ∈ Icc a b) (v : ℝ) (hv : v ∈ Icc a b) :
      f u - f v ≤ f b - f a + (b - a) * (2 * r) := by
    linarith only [h.loss hab hu.1 le_rfl hu.2, h.loss hab le_rfl hv.2 hv.1,
      mul_le_mul_of_nonneg_left hu.1 hr, mul_le_mul_of_nonneg_left hv.2 hr]
  exact abs_sub_le_iff.mpr ⟨hbound x hx y hy, hbound y hy x hx⟩

end UniqueCFT.Selection
end
