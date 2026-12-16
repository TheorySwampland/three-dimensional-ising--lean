module

public import UniqueCFT.Observation.Entropy.Holder
public import UniqueCFT.Observation.Entropy.Sum
public import UniqueCFT.Observation.FiniteDifference.Covariance

/-! Localizing the likelihood increment. Exterior coordinates contribute
the same positive factor at the two parameter values. The input law,
including its exterior marginal, is allowed to be different. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {Γ : Measure Ω} {Γ' : Measure Ω'} {u v g : Ω → ℝ} {E : ℝ}

/-- A weighted square estimate is an L² estimate under the input law. -/
theorem LogMomentBound.l2Bound (h : LogMomentBound Γ u v g E)
    (hu : IsDensity Γ u) (hv : IsDensity Γ v) (hg : IsDensity Γ g) (hE : 0 ≤ E) :
    L2Bound (densityMeasure Γ g) (fun x => Real.log (v x) - Real.log (u x)) E := by
  have ha : densityMeasure Γ g ≪ Γ := withDensity_absolutelyContinuous _ _
  have hm := hv.integrable.aemeasurable.log.sub hu.integrable.aemeasurable.log
  apply L2Bound.of_integral_le _ hE
  · rw [hg.integral_densityMeasure]
    exact h.integral_le
  · apply (memLp_two_iff_integrable_sq (hm.mono_ac ha).aestronglyMeasurable).mpr
    exact (hg.integrable_densityMeasure_iff _).mpr h.integrable

/-- Reconstruct the two weighted estimates used by the finite difference
argument after accumulating local changes under each input law. -/
theorem LogSquareBound.of_l2Bound (hu : IsDensity Γ u) (hv : IsDensity Γ v)
    (hU : L2Bound (densityMeasure Γ u) (fun x => Real.log (v x) - Real.log (u x)) E)
    (hV : L2Bound (densityMeasure Γ v) (fun x => Real.log (v x) - Real.log (u x)) E) :
    LogSquareBound Γ u v E :=
  of_memLp hu hv hU.memLp hV.memLp hU.integral_le hV.integral_le

/-- A conditional estimate transports to the whole observation whenever
the factor for the exterior record is unchanged along the path. -/
theorem LogMomentBound.pullback_of_factor (h : LogMomentBound Γ u v g E)
    (hu : IsDensity Γ u) (hv : IsDensity Γ v) (hg : IsDensity Γ g) (hE : 0 ≤ E)
    {T : Ω' → Ω} (hT : MeasurePreserving T Γ' (densityMeasure Γ g))
    {u' v' q : Ω' → ℝ} (hq : ∀ᵐ x ∂Γ', 0 < q x)
    (hU : ∀ᵐ x ∂Γ', u' x = q x * u (T x))
    (hV : ∀ᵐ x ∂Γ', v' x = q x * v (T x)) :
    L2Bound Γ' (fun x => Real.log (v' x) - Real.log (u' x)) E := by
  have ha : densityMeasure Γ g ≪ Γ := withDensity_absolutelyContinuous _ _
  have h₁ := hT.quasiMeasurePreserving.ae (hu.positive.filter_mono ha.ae_le)
  have h₂ := hT.quasiMeasurePreserving.ae (hv.positive.filter_mono ha.ae_le)
  apply ((h.l2Bound hu hv hg hE).comp hT).congr
  filter_upwards [hq, hU, hV, h₁, h₂] with x hx he hf h₃ h₄
  rw [Function.comp_apply, he, hf, Real.log_mul hx.ne' h₃.ne', Real.log_mul hx.ne' h₄.ne',
    add_sub_add_left_eq_sub]

/-- The final two weighted estimates imply the exact coefficient used in
the observation table, with no extra loss at the change of measure. -/
theorem likelihood_difference_of_l2Bound {w F : Ω → ℝ} {B N L h δ : ℝ}
    (hu : IsDensity Γ u) (hv : IsDensity Γ v) (hw : IsDensity Γ w)
    (hstep : ∀ z ∈ ({v, w} : Set (Ω → ℝ)), ∀ z' ∈ ({u, z} : Set (Ω → ℝ)),
      L2Bound (densityMeasure Γ z') (fun x => Real.log (z x) - Real.log (u x))
        (B * N ^ 4 * L * h ^ (1 - δ)))
    (hm : AEMeasurable F Γ) (hF : ∀ᵐ x ∂Γ, |F x| ≤ 1) (hh : 0 < h) :
    |(expectation Γ v F - expectation Γ w F) / (2 * h) -
      logCovariance Γ u v w F / (2 * h)| ≤
      4 * B ^ 2 * N ^ 8 * L ^ 2 * h ^ (1 - 2 * δ) :=
  likelihood_difference_holder hu hv hw
    (.of_l2Bound hu hv (hstep v (by simp) u (by simp)) (hstep v (by simp) v (by simp)))
    (.of_l2Bound hu hw (hstep w (by simp) u (by simp)) (hstep w (by simp) w (by simp)))
    hm hF hh

end UniqueCFT.Observation
end
