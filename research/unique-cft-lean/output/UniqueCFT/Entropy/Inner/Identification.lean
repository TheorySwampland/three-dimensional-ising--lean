module

public import UniqueCFT.Entropy.Inner.Mean
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Angular identification of the masked contacts, the long-arm reading
and its initial slope. All equalities hold at the original lattice radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

open Real
variable {S : Finset Site → ℝ} {c ε r a b : ℝ} {w : ℝ → ℝ}

theorem measurable_angleMean (S : Finset Site → ℝ) (hm : Mask (angleMask w) ε) (r : ℝ) :
    Measurable (angleMean S r w) := by
  have h := ((measurable_foldedWeight hm).comp measurable_snd).mul (measurable_capCharge S r)
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem relativeContact_mean (ht : TranslationInvariant S) (hb : SiteBound S c)
    (hr : 0 < r) (hm : Mask (angleMask w) ε) (ha : 0 ≤ a) (hb' : 0 ≤ b) :
    relativeContact S r (angleMask w r) a b =
      ∫ s in Ico 0 a, angleMean S r w (s+b) - angleMean S r w s := by
  rw [relativeContact_angle ht hb hr hm ha hb']
  refine setIntegral_congr_fun measurableSet_Ico fun s _ => ?_
  rw [angleMean, angleMean, ← integral_sub (integrable_charge hb hm _ _)
    (integrable_charge hb hm _ _)]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  rw [mul_sub, foldedWeight_eq w hθ]

/-- The long-arm reading is the integral of the residual angular
charge over all shorter front lengths. -/
theorem armLimit_angle (h : StripEntropy S c) (hr : 0 < r)
    (hm : Mask (angleMask w) ε) (ha : 0 ≤ a) :
    armLimit (relativeContact S r (angleMask w r)) a =
      ∫ s in Ico 0 a, fullMean S r w - angleMean S r w s := by
  have ht := (relative_armLaw h hr hm (angleMask_add w r)).tendsto_limit ha
  have hi := angleMean_tendsto h.submod h.site hr hm
  have hm' := measurable_angleMean S hm r
  have he : Tendsto
      (fun b => ∫ s in Ico 0 a, angleMean S r w (s+b) - angleMean S r w s)
      atTop (𝓝 (∫ s in Ico 0 a, fullMean S r w - angleMean S r w s)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (F := fun b s => angleMean S r w (s+b) - angleMean S r w s)
      (μ := volume.restrict (Ico 0 a)) (fun _ => 2 * (π * (r^2 * (2*c))))
    · exact .of_forall fun _ => ((hm'.comp (measurable_id.add measurable_const)).sub
        hm').aestronglyMeasurable
    · refine .of_forall fun _ => .of_forall fun _ => ?_
      rw [Real.norm_eq_abs, two_mul]
      exact (abs_sub _ _).trans (add_le_add (angleMean_abs_le h.site hm _ _)
        (angleMean_abs_le h.site hm _ _))
    · exact integrable_const _
    · exact .of_forall fun s =>
        (hi.comp (show Tendsto (fun b => s+b) atTop atTop from
          tendsto_const_nhds.add_atTop tendsto_id)).sub_const _
  exact tendsto_nhds_unique_of_eventuallyEq ht he
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hb =>
      relativeContact_mean h.translate h.site hr hm ha hb)

/-- Residual charge is the continuous right derivative of the
long-arm reading, including its value at length zero. -/
theorem armLimit_deriv_angle (h : StripEntropy S c) (hr : 0 < r)
    (hm : Mask (angleMask w) ε) (ha : 0 ≤ a) :
    HasDerivWithinAt (armLimit (relativeContact S r (angleMask w r)))
      (fullMean S r w - angleMean S r w a) (Ici 0) a := by
  let f := fun s => fullMean S r w - angleMean S r w s
  have hc (s : ℝ) (hs : 0 ≤ s) : ContinuousAt f s :=
    continuousAt_const.sub (angleMean_continuousAt h.site hr hm hs)
  have hi : IntervalIntegrable f volume 0 a :=
    ContinuousOn.intervalIntegrable_of_Icc ha fun s hs => (hc s hs.1).continuousWithinAt
  have hmeas : Measurable f := measurable_const.sub (measurable_angleMean S hm r)
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter (hc a ha)
  have he : EqOn (armLimit (relativeContact S r (angleMask w r)))
      (fun x => ∫ s in (0 : ℝ)..x, f s) (Ici 0) := by
    intro x hx
    dsimp only
    rw [armLimit_angle h hr hm hx, intervalIntegral.integral_of_le hx,
      Measure.restrict_congr_set Ico_ae_eq_Ioc]
  exact hd.hasDerivWithinAt.congr he (he ha)

/-- Exact identification of the initial slope with the limiting
angular charge. -/
theorem armSlope_angle (h : StripEntropy S c) (hr : 0 < r)
    (hm : Mask (angleMask w) ε) :
    armSlope (relativeContact S r (angleMask w r)) = fullMean S r w := by
  have hd := armLimit_deriv_angle h hr hm le_rfl
  rw [angleMean_zero S hr w, sub_zero] at hd
  have he := (relative_armLaw h hr hm (angleMask_add w r)).hasDerivWithinAt_limit
  exact (he.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
    (hd.derivWithin (uniqueDiffWithinAt_Ici _))

end UniqueCFT.Entropy.Sweep.Inner
end
