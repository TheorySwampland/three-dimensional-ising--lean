module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! Two estimates from the logarithmic disk derivative. The pair signal
is bounded, while the straight slope is only integrated, without any
pointwise bound on its size. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open MeasureTheory Real Set Filter

/-- B is the disk remainder, Y the straight slope, X the pair signal.
The rates are expressed at logarithmic radius t. -/
structure DiskRate (B Y X : ℝ → ℝ) (K : ℝ) : Prop where
  regular : ∀ a b, AbsolutelyContinuousOnInterval B a b
  derivative : ∀ᵐ z, deriv B z = π * (Y z - X z)
  nonneg : ∀ z, 0 ≤ Y z
  pair : ∀ z, X z ≤ K

namespace DiskRate

variable {B Y X : ℝ → ℝ} {K a b : ℝ}

theorem loss (h : DiskRate B Y X K) (hab : a ≤ b) :
    B a - B b ≤ π * K * (b - a) := by
  have ht := intervalIntegral.integral_mono_ae hab
    (intervalIntegrable_const (c := -(π * K))) ((h.regular a b).intervalIntegrable_deriv)
    (h.derivative.mono fun z hz => by
      change -(π * K) ≤ deriv B z
      rw [hz]
      linarith only [mul_nonneg pi_pos.le (h.nonneg z),
        mul_le_mul_of_nonneg_left (h.pair z) pi_pos.le])
  rw [intervalIntegral.integral_const, smul_eq_mul, (h.regular a b).integral_deriv_eq_sub] at ht
  linarith only [ht]

/-- The two physical radii compared by a single upper contact satisfy
r ≤ R+2r ≤ 4r, uniformly on the selected sector. -/
theorem gap (h : DiskRate B Y X K) (hk : 0 ≤ K) (t : ℝ)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (hu : R ≤ 2 * r) :
    B (t + log r) - B (t + log (R + 2 * r)) ≤ π * K * log 4 := by
  have hx : 0 < R + 2 * r := by linarith
  have hl := log_le_log hr (by linarith : r ≤ R + 2 * r)
  have hb := log_le_log hx (by linarith : R + 2 * r ≤ 4 * r)
  rw [log_mul (by norm_num) hr.ne'] at hb
  exact (h.loss (add_le_add_right hl t)).trans
    (mul_le_mul_of_nonneg_left (by linarith only [hb]) (mul_nonneg pi_pos.le hk))

/-- The positive-time cumulative slope is at most affine as soon as
the disk remainder has an upper bound on that half-line. -/
theorem cumulative (h : DiskRate B Y X K) (hab : a ≤ b)
    (hy : IntervalIntegrable Y volume a b) :
    π * (∫ z in a..b, Y z) ≤ B b - B a + π * K * (b - a) := by
  have hu := (h.regular a b).intervalIntegrable_deriv
  have hv := hu.add (intervalIntegrable_const (c := π * K))
  have ht := intervalIntegral.integral_mono_ae hab (hy.const_mul π) hv
    (h.derivative.mono fun z hz => by
      change π * Y z ≤ deriv B z + π * K
      rw [hz]
      linarith only [mul_le_mul_of_nonneg_left (h.pair z) pi_pos.le])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hu intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, (h.regular a b).integral_deriv_eq_sub] at ht
  linarith only [ht]

end DiskRate
end UniqueCFT.Geometry
end
