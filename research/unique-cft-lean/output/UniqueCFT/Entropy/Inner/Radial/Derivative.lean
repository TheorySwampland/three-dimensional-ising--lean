module

public import UniqueCFT.Entropy.Inner.Radial.Density
public import UniqueCFT.Entropy.Inner.Polygon.Radial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! The total angular speed and the derivative of the swept integral
at the matching radius. The radial entropy is differentiable almost
everywhere at fixed inradius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open Real Set Geometry.Polygon MeasureTheory Filter
open scoped Topology

variable {S : Finset Site → ℝ} {M q t : ℝ} {n : ℕ}

theorem integral_radialWeight (hn : 2 ≤ n) :
    (∫ θ in Ioo 0 (turn n), radialWeight n θ) = 2 * tan (turn n / 2) - turn n := by
  have hs := continuous_sin.intervalIntegrable (μ := volume) 0 (turn n)
  have hc := continuous_cos.intervalIntegrable (μ := volume) 0 (turn n)
  have hi : IntervalIntegrable (fun _ => (1 : ℝ)) volume 0 (turn n) :=
    intervalIntegrable_const
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (turn_half hn).1.le]
  unfold radialWeight
  rw [intervalIntegral.integral_sub (hs.const_mul _) (hi.sub hc),
    intervalIntegral.integral_sub hi hc, intervalIntegral.integral_const_mul,
    integral_sin, integral_cos, intervalIntegral.integral_const, sin_zero, cos_zero, smul_eq_mul]
  linarith only [(radial_trig hn).1]

theorem radialWeight_mass (hn : 2 ≤ n) :
    n * (∫ θ in Ioo 0 (turn n), radialWeight n θ) = sideFactor n - π := by
  rw [integral_radialWeight hn, mul_sub, turn_mul (show 0 < n by omega), sideFactor]

theorem measurable_arcDensity (S : Finset Site → ℝ) (n : ℕ) (q r : ℝ) :
    Measurable (arcDensity S n q r) := by
  have hm : Measurable (fun p : ℝ × ℝ => (p.1 * radialWeight n p.2) *
      rootCost S (centered n q r) (radialChart n q p)) :=
    (measurable_fst.mul ((continuous_radialWeight n).measurable.comp measurable_snd)).mul
      (measurable_rootCost S (K := fun _ => centered n q r)
        (measurable_snd (window_centered n q r).measurable)
        (continuous_radialChart n q).measurable)
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem arcDensity_deriv (h : StripEntropy S M) (hn : 2 ≤ n) (ht : exp t < q) :
    HasDerivAt (fun x => ∫ u in exp t..exp x, arcDensity S n q (exp t) u)
      (arcDensity S n q (exp t) (exp t) * exp t) t := by
  have hd := intervalIntegral.integral_hasDerivAt_right
    (arcDensity_intervalIntegrable h n q (exp t) (exp t) (exp t))
    (measurable_arcDensity S n q (exp t)).stronglyMeasurable.stronglyMeasurableAtFilter
    (arcDensity_continuousAt h hn (exp_pos t) ht)
  exact hd.comp t (hasDerivAt_exp t)

theorem radial_ae_differentiable (h : StripEntropy S M) (hn : 2 ≤ n) (hq : 0 < q) :
    ∀ᵐ t ∂volume.restrict (Iio (log q)),
      DifferentiableAt ℝ (fun x => polygonCost S n q (exp x)) t := by
  have hd (k : ℕ) : ∀ᵐ t ∂volume, t ∈ Icc (log q - k) (log q) →
      DifferentiableAt ℝ (fun x => polygonCost S n q (exp x)) t := by
    have ha := sub_le_self (log q) (Nat.cast_nonneg k)
    simpa only [uIcc_of_le ha] using (radial_ac h.site hn hq ha).ae_differentiableAt
  rw [ae_restrict_iff' measurableSet_Iio]
  filter_upwards [ae_all_iff.mpr hd] with t hh ht
  obtain ⟨k,hk⟩ := exists_nat_gt (log q - t)
  exact hh k ⟨by linarith only [hk],le_of_lt ht⟩

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
