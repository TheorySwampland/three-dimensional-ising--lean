module

public import UniqueCFT.Selection.Inner.Polygon.Moment
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The unit-arm cost is bounded by the normalized slope moment
with constant one. The power substitution uses the open left endpoint,
so the singular derivative at zero is harmless. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology


theorem integral_le_slopeMoment {γ : ℝ} {j : ℝ → ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hm : AntitoneOn j (Ici 0)) (hi : IntegrableOn j (Ioc 0 1))
    (hj : IntegrableOn (fun v => γ * v ^ (γ-1) * j v) (Ioc 0 1)) :
    (∫ v in Ioc 0 1, j v) ≤ slopeMoment γ j := by
  let f := fun v : ℝ => v ^ γ
  have hs : StrictMonoOn f (Icc 0 1) := fun _ ha _ _ hab => rpow_lt_rpow ha.1 hab hγ
  have he : f '' Ioc 0 1 = Ioc 0 1 := by
    have hc : Continuous f := continuous_id.rpow_const (fun _ => Or.inr hγ.le)
    rw [hc.continuousOn.image_Ioc_of_strictMonoOn zero_le_one hs]
    simp only [f, zero_rpow hγ.ne', one_rpow]
  have hd (x : ℝ) (hx : x ∈ Ioc 0 1) :
      HasDerivWithinAt f (γ * x ^ (γ-1)) (Ioc 0 1) x :=
    (hasDerivAt_rpow_const (Or.inl hx.1.ne')).hasDerivWithinAt
  have hinj := hs.injOn.mono Ioc_subset_Icc_self
  have hk := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioc hd hinj j).mp (he.symm ▸ hi)
  rw [← he, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hd hinj j]
  refine integral_mono_ae hk hj ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  have ht : v ≤ f v := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge hv.1 hv.2 hγ'
  have hn := mul_nonneg hγ.le (rpow_nonneg hv.1.le (γ-1))
  rw [smul_eq_mul, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (hm hv.1.le (hv.1.le.trans ht) ht) hn

end UniqueCFT.Selection.FiniteArm
end
