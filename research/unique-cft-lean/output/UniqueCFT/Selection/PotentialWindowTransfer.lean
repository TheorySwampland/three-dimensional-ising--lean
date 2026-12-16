module

public import UniqueCFT.Selection.PotentialAngleLaw
import Mathlib.Tactic.Linarith

/-! Transfer nonnegative error estimates from the smoothed work density
to bounded physical angle, radius and time tests. The comparison
constant is independent of the time center and the two aperture indices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set
open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {β : Ω → ℝ}
  {φ f : ℝ → ℝ} {χ : ℝ × ℝ → ℝ} {C p α a b B : ℝ}

/-- The product density of the physical experiment is bounded by the
reference work density, uniformly for all time translations. -/
theorem AngleWindow.observation_bound (h : AngleWindow μ β f C)
    (hd : PhysicalDensity φ χ a b B) (hp : 0 < p) (hp' : p ≤ 1 / 2) (hα : 0 < α) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, ∀ᵐ z ∂motionLaw a b,
      0 ≤ observationWeight f φ χ t z ∧ observationWeight f φ χ t z ≤
        K * (workDensity p z.1 * timeKernel α (z.2.2 - t)) := by
  obtain ⟨A, hA, ht⟩ := hd.time.dominated hα
  have hC := h.cap
  have hB := hd.label.nonneg
  refine ⟨2 * C / p * (B * A), by positivity, fun t => ?_⟩
  have hn : ∀ᵐ z ∂motionLaw a b, 0 ≤ radiusWeight φ χ t z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (hd.nonneg t)
  have hb : ∀ᵐ z ∂motionLaw a b, |χ z.2.1| ≤ B :=
    Measure.quasiMeasurePreserving_snd.ae (hd.label.bound_prod (volume : Measure ℝ))
  filter_upwards [motionLaw.angle a b, hn, hb] with z hz hn' hb'
  have hf := h.dominated hp hp' hz
  have hχ := (le_abs_self _).trans hb'
  have hφ := (le_abs_self _).trans (ht (z.2.2 - t))
  have hweight := mul_le_mul hχ hφ (hd.time_nonneg _) hB
  refine ⟨mul_nonneg (h.nonneg _) hn', ?_⟩
  exact (mul_le_mul hf hweight hn' ((h.nonneg _).trans hf)).trans_eq (by ring)

variable [IsProbabilityMeasure μ]

/-- Both integrability and the finite estimate pass to the physical
experiment. Vanishing by failure of integrability cannot enter here. -/
theorem AngleWindow.work_bound (h : AngleWindow μ β f C)
    (hd : PhysicalDensity φ χ a b B) (hp : 0 < p) (hp' : p ≤ 1 / 2) (hα : 0 < α) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : ℝ) (W : MotionPoint → ℝ), Measurable W →
      (∀ᵐ z ∂motionLaw a b, 0 ≤ W z) → Integrable (workWeight α p t W) (motionLaw a b) →
      Integrable (W ∘ motionProjection β) (physicalLaw a b φ χ t μ) ∧
        0 ≤ (∫ z, W (motionProjection β z) ∂physicalLaw a b φ χ t μ) ∧
        (∫ z, W (motionProjection β z) ∂physicalLaw a b φ χ t μ) ≤
          K * workAverage α a b p t W := by
  obtain ⟨K, hK, hbound⟩ := h.observation_bound hd hp hp' hα
  refine ⟨K, hK, fun t W hm hn hi => ?_⟩
  let D := observationWeight f φ χ t
  have hD : Measurable (fun z => ENNReal.ofReal (D z)) :=
    (h.weight_measurable hd t).ennreal_ofReal
  have hm' : AEStronglyMeasurable W ((physicalLaw a b φ χ t μ).map (motionProjection β)) :=
    hm.aestronglyMeasurable
  have hd' : ∀ᵐ z ∂motionLaw a b, ENNReal.ofReal (D z) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hcompare : ∀ᵐ z ∂motionLaw a b, (ENNReal.ofReal (D z)).toReal • W z ≤
      K * workWeight α p t W z := by
    filter_upwards [hbound t, hn] with z hz hW
    rw [smul_eq_mul, ENNReal.toReal_ofReal (show 0 ≤ D z from hz.1), workWeight]
    exact (mul_le_mul_of_nonneg_right hz.2 hW).trans_eq (by ring)
  have hn' : ∀ᵐ z ∂motionLaw a b, 0 ≤ (ENNReal.ofReal (D z)).toReal • W z :=
    hn.mono fun _ hz => mul_nonneg ENNReal.toReal_nonneg hz
  have hint : Integrable (fun z => (ENNReal.ofReal (D z)).toReal • W z) (motionLaw a b) := by
    apply (hi.const_mul K).mono' (hD.ennreal_toReal.smul hm).aestronglyMeasurable
    filter_upwards [hcompare, hn'] with z hz hz'
    exact (Real.norm_eq_abs _).le.trans ((abs_of_nonneg hz').le.trans hz)
  rw [← integrable_map_measure hm' h.projection.aemeasurable,
    ← integral_map h.projection.aemeasurable hm', h.pushforward hd,
    integrable_withDensity_iff_integrable_smul' hD hd',
    integral_withDensity_eq_integral_toReal_smul hD hd']
  have he := integral_mono_ae hint (hi.const_mul K) hcompare
  rw [integral_const_mul] at he
  exact ⟨hint, integral_nonneg_of_ae hn', he⟩

/-- The physical work vanishes along every filter where the reference
work average tends to zero. -/
theorem AngleWindow.work_tendsto (h : AngleWindow μ β f C)
    (hd : PhysicalDensity φ χ a b B) (hp : 0 < p) (hp' : p ≤ 1 / 2) (hα : 0 < α)
    {ι : Type*} {l : Filter ι} {W : ι → MotionPoint → ℝ} {t : ι → ℝ}
    (hi : ∀ᶠ j in l, Measurable (W j) ∧ (∀ᵐ z ∂motionLaw a b, 0 ≤ W j z) ∧
      Integrable (workWeight α p (t j) (W j)) (motionLaw a b))
    (hl : Tendsto (fun j => workAverage α a b p (t j) (W j)) l (𝓝 0)) :
    (∀ᶠ j in l, Integrable (W j ∘ motionProjection β) (physicalLaw a b φ χ (t j) μ)) ∧
    Tendsto (fun j => ∫ z, W j (motionProjection β z) ∂physicalLaw a b φ χ (t j) μ) l (𝓝 0) := by
  obtain ⟨K, _, hK⟩ := h.work_bound hd hp hp' hα
  have hb := hi.mono fun j hj => hK (t j) (W j) hj.1 hj.2.1 hj.2.2
  have ht := hl.const_mul K
  rw [mul_zero] at ht
  exact ⟨hb.mono fun _ hj => hj.1,
    squeeze_zero' (hb.mono fun _ hj => hj.2.1) (hb.mono fun _ hj => hj.2.2) ht⟩

end UniqueCFT.Selection
end
