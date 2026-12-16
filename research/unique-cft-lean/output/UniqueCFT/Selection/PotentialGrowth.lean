module

public import UniqueCFT.Selection.PotentialMoment
public import UniqueCFT.Selection.PotentialRadius
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith

/-! Polynomial bounds for the raw two-radius potential imply absolute
integrability against the time kernel and the same degree bound after
smoothing. The degree and coefficient may depend on the aperture. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set

/-- Growth of a fixed raw reading in absolute log-time, uniform in the
two labels up to a null set. -/
structure RadiusGrowth (F : ℝ × ℝ → ℝ) (a b C : ℝ) (d : ℕ) : Prop where
  width : a < b
  nonneg : 0 ≤ C
  measurable : Measurable F
  bound : ∀ᵐ z ∂radiusLaw a b, |F (logRadii z)| ≤ C * (1 + |z.2|) ^ d

variable {F : ℝ × ℝ → ℝ} {α a b C : ℝ} {d : ℕ}

/-- Centered polynomial envelope on the product sampling space. -/
theorem RadiusGrowth.envelope (h : RadiusGrowth F a b C d) (hα : 0 < α) (t : ℝ) :
    ∀ᵐ z ∂radiusLaw a b, |timeKernel α (z.2 - t) * F (logRadii z)| ≤
      (C * (1 + |t|) ^ d) * weightedKernel α d (z.2 - t) := by
  filter_upwards [h.bound] with z hz
  rw [abs_mul, abs_of_nonneg (timeKernel_nonneg hα _)]
  have hshift := hz.trans (mul_le_mul_of_nonneg_left (polynomial_shift d z.2 t) h.nonneg)
  refine (mul_le_mul_of_nonneg_left hshift (timeKernel_nonneg hα _)).trans_eq ?_
  unfold weightedKernel
  ring

/-- Absolute integrability of the centered reference reading. -/
theorem RadiusGrowth.data (h : RadiusGrowth F a b C d) (hα : 0 < α) :
    RadiusData α a b F := by
  have := labelSquare.probability h.width
  refine ⟨h.measurable, ?_⟩
  have hw := ((weightedKernel_integrable hα d).comp_snd (labelSquare a b)).const_mul C
  apply hw.mono'
  · exact (((continuous_timeKernel α).measurable.comp measurable_snd).mul
      (h.measurable.comp measurable_logRadii)).aestronglyMeasurable
  · simpa only [sub_zero, abs_zero, add_zero, one_pow, mul_one, Real.norm_eq_abs,
      Pi.mul_apply, Function.comp_apply, radiusLaw, observationLaw] using h.envelope hα 0

/-- The smoothed potential has at most the same degree of growth. -/
theorem RadiusGrowth.smoothed (h : RadiusGrowth F a b C d) (hα : 0 < α) (t : ℝ) :
    |radiusTable α a b F t| ≤
      (C * (1 + |t|) ^ d) * (∫ u, weightedKernel α d u) := by
  have := labelSquare.probability h.width
  have hw := ((weightedKernel_translate hα d t).comp_snd (labelSquare a b)).const_mul
    (C * (1 + |t|) ^ d)
  have he := abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hw (h.envelope hα t))
  rw [integral_const_mul, integral_fun_snd (fun u => weightedKernel α d (u - t)),
    probReal_univ, one_smul, integral_sub_right_eq_self] at he
  exact he

/-- The polynomial upper bound needed in the prefix-sum estimate. -/
theorem RadiusGrowth.polynomial (h : RadiusGrowth F a b C d) (hα : 0 < α) :
    PolynomialUpper (sample (radiusTable α a b F)) := by
  let K := ∫ u, weightedKernel α d u
  have hK : 0 ≤ K := integral_nonneg fun u =>
    mul_nonneg (timeKernel_nonneg hα _) (pow_nonneg (by positivity) _)
  refine ⟨C * 2 ^ d * K, d, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow := pow_le_pow_left₀ (show 0 ≤ 1 + |(n : ℝ)| by positivity)
    (show 1 + |(n : ℝ)| ≤ 2 * n by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      linarith only [hn']) d
  rw [mul_pow] at hpow
  refine (le_abs_self _).trans ((h.smoothed hα n).trans ?_)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow h.nonneg) hK).trans_eq
    (by ring)

end UniqueCFT.Selection
end
