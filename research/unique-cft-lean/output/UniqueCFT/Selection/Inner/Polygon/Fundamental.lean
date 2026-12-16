module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Radial comparison by integrating derivative errors backwards from
a common endpoint. The majorant is parametrized by distance to that
endpoint and need only hold almost everywhere on the open ray. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology


namespace PolygonLabel

variable {f g F : ℝ → ℝ} {a b : ℝ}

theorem fundamental (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) (he : f b = g b)
    (hh : ∀ᵐ s ∂volume.restrict (Iio b), |deriv f s - deriv g s| ≤ F (b-s))
    (hi : IntegrableOn F (Ioc 0 (b-a))) :
    |f a - g a| ≤ ∫ w in Ioc 0 (b-a), F w := by
  have hp := sub_nonneg.mpr hab
  have hi' := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hp).mpr hi).comp_sub_left b
  rw [sub_zero,sub_sub_cancel] at hi'
  have hu : ∀ᵐ s ∂volume.restrict (Icc a b), |deriv f s - deriv g s| ≤ F (b-s) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact hh.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Iio_self le_rfl))
  have hz : |f a - g a| = |∫ s in a..b, deriv f s - deriv g s| := by
    rw [intervalIntegral.integral_sub hf.intervalIntegrable_deriv hg.intervalIntegrable_deriv,
      hf.integral_deriv_eq_sub,hg.integral_deriv_eq_sub,he,sub_sub_sub_cancel_left,abs_sub_comm]
  rw [hz]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans
    ((intervalIntegral.integral_mono_ae_restrict hab
      (hf.intervalIntegrable_deriv.sub hg.intervalIntegrable_deriv).abs hi'.symm hu).trans_eq ?_)
  rw [intervalIntegral.integral_comp_sub_left,sub_self,intervalIntegral.integral_of_le hp]

end PolygonLabel

end UniqueCFT.Selection.FiniteArm
end
