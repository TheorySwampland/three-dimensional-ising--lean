module

public import UniqueCFT.Selection.PotentialWingCost
public import UniqueCFT.Selection.PotentialCharge

/-! Integrate the isolated-wedge estimate in its physical order. For
each fixed angle the time smoothing is already present in the wedge
bound. The two cap remainders can use a common transverse measure by
taking a disjoint union of their parameter spaces. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set
open scoped Interval

/-- First smooth an error over time and the two reference labels at
a fixed normalized angular coordinate. -/
def angleSlice (α a b t : ℝ) (E : MotionPoint → ℝ) (u : ℝ) :=
  ∫ z, timeKernel α (z.2 - t) * E (u, z) ∂radiusLaw a b

variable {U : ℝ × ℝ → ℝ → ℝ} {α a b p q c ε η C t R K : ℝ} {d : ℕ}
  {W E : MotionPoint → ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
  {ϑ Z : Ω → ℝ}

/-- Write the common work average as an iterated angular average. -/
theorem workAverage.slices (hab : a < b) (he : Integrable (workWeight α p t E) (motionLaw a b)) :
    IntervalIntegrable (fun u => workDensity p u * angleSlice α a b t E u) volume 0 1 ∧
      workAverage α a b p t E =
        ∫ u in (0 : ℝ)..1, workDensity p u * angleSlice α a b t E u := by
  have := labelSquare.probability hab
  have : SFinite (radiusLaw a b) := by unfold radiusLaw observationLaw; infer_instance
  unfold motionLaw at he
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    simpa only [IntegrableOn, workWeight, integral_const_mul, angleSlice] using he.integral_prod_left
  · unfold workAverage motionLaw
    rw [integral_prod _ he, intervalIntegral.integral_of_le zero_le_one]
    simp only [workWeight, integral_const_mul, angleSlice]

/-- A fixed-angle wedge comparison yields the precise small coefficient
multiplying the weighted cap remainder. -/
theorem workAverage.wedge_bound (hab : a < b) (hp : 0 < p) (hp' : p < 1)
    (hq : p ≤ q) (hc : 0 < c) (hc' : c ≤ 1) (hε : 0 < ε) (hK : 0 ≤ K)
    (he : Integrable (workWeight α p t E) (motionLaw a b))
    (hϑ : Measurable ϑ) (hZ : Measurable Z)
    (hn : ∀ᵐ z ∂μ, 0 < ϑ z ∧ 0 ≤ Z z)
    (hi : Integrable (fun z => capWeight p ε (ϑ z) * Z z) μ)
    (hu : ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) 1), angleSlice α a b t E u ≤
      R + K * ∫ z, capCharge c q ε u (ϑ z) * Z z ∂μ) :
    workAverage α a b p t E ≤ R + K * (chargeFactor p c q ε *
      ∫ z, capWeight p ε (ϑ z) * Z z ∂μ) := by
  obtain ⟨h₁, h₂⟩ := workAverage.slices hab he
  obtain ⟨hj, hl⟩ := capCharge.joint hp hp' hq hc hc' hε hϑ hZ hn hi
  rw [h₂, intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_of_le zero_le_one] at hl
  have h₃ := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    ((workDensity.integrable hp).mul_const R)
  have h₄ := hj.integral_prod_left.const_mul K
  have ht := integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h₁)
    (Integrable.add h₃ h₄) (by
      filter_upwards [hu, ae_restrict_mem measurableSet_Ioc] with u h₅ h₆
      have hm := mul_le_mul_of_nonneg_left h₅ (workDensity.dominates hp hp' h₆.1.le).1
      simp only [Pi.add_apply, mul_assoc (workDensity p u), integral_const_mul]
      refine hm.trans_eq ?_
      ring)
  simp only [Pi.add_apply] at ht
  have hmass := workDensity.mass hp
  rw [intervalIntegral.integral_of_le zero_le_one] at hmass
  rw [integral_add h₃ h₄, integral_mul_const, hmass, one_mul, integral_const_mul] at ht
  exact ht.trans (add_le_add_right (mul_le_mul_of_nonneg_left hl hK) _)

/-- Full angular transport estimate from the physical wing comparison
and the smoothed isolated-wedge inequality. -/
theorem AngularBounds.transport_of_wedge (h : AngularBounds U a b η C d)
    (hα : 0 < α) (hp : 0 < p) (hp' : p ≤ 1 / 2)
    (hq : p ≤ q) (hc : 0 < c) (hc' : c ≤ 1) (hε : ε ∈ Ioc 0 η) (hK : 0 ≤ K)
    (hw : Integrable (workWeight α p t W) (motionLaw a b))
    (he : Integrable (workWeight α p t E) (motionLaw a b))
    (hu : ∀ᵐ z ∂motionLaw a b, angleJump (U (logRadii z.2)) (ε * z.1) ≤ 8 * W z + E z)
    (hϑ : Measurable ϑ) (hZ : Measurable Z)
    (hn : ∀ᵐ z ∂μ, 0 < ϑ z ∧ 0 ≤ Z z)
    (hi : Integrable (fun z => capWeight p ε (ϑ z) * Z z) μ)
    (hs : ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) 1), angleSlice α a b t E u ≤
      R + K * ∫ z, capCharge c q ε u (ϑ z) * Z z ∂μ) :
    angularPenalty α a b p ε U t ≤ jumpConstant *
      (8 * workAverage α a b p t W + (R + K * (chargeFactor p c q ε *
        ∫ z, capWeight p ε (ϑ z) * Z z ∂μ))) := by
  have hl := workAverage.wedge_bound h.width hp
    (hp'.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)) hq hc hc' hε.1 hK he hϑ hZ hn hi hs
  exact (h.transport hα hp hp' hε hw he hu).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right hl _) jumpConstant_pos.le)

end UniqueCFT.Selection
end
