module

public import UniqueCFT.Selection.PotentialWindowTransfer
public import UniqueCFT.Selection.PotentialMotion

/-! Fixed-aperture angular work disappears on quiet endpoints.
The exponential kernel converts the derivative estimate at each time
to a one-unit increment estimate, so the physical work bound follows
with the late-time limit taken first. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set Real
open scoped Topology

variable {α a b p t s : ℝ} {W : MotionPoint → ℝ}

theorem workAverage.nonneg (hp : 0 < p) (hp' : p < 1) (hα : 0 < α)
    (hn : ∀ᵐ z ∂motionLaw a b, 0 ≤ W z) (t : ℝ) : 0 ≤ workAverage α a b p t W := by
  apply integral_nonneg_of_ae
  filter_upwards [hn, motionLaw.angle a b] with z hz hz'
  exact mul_nonneg (workDensity.dominates hp hp' hz'.1.le).1
    (mul_nonneg (timeKernel_nonneg hα _) hz)

/-- Positive smoothed angular work has a common time-shift comparison. -/
theorem workAverage.shift (hp : 0 < p) (hp' : p < 1) (hα : 0 < α)
    (hn : ∀ᵐ z ∂motionLaw a b, 0 ≤ W z)
    (hi : Integrable (workWeight α p t W) (motionLaw a b)) (hs : |s - t| ≤ 1) :
    workAverage α a b p s W ≤ Real.exp α * workAverage α a b p t W := by
  unfold workAverage
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (hi.const_mul _) ?_
  · filter_upwards [hn, motionLaw.angle a b] with z hz hz'
    exact mul_nonneg (workDensity.dominates hp hp' hz'.1.le).1
      (mul_nonneg (timeKernel_nonneg hα _) hz)
  · filter_upwards [hn, motionLaw.angle a b] with z hz hz'
    have hnear : |t - s| ≤ 1 := by rwa [abs_sub_comm]
    have he := timeKernel_add hα hnear (z.2.2 - t)
    rw [show z.2.2 - t + (t - s) = z.2.2 - s by ring] at he
    have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hz)
      (workDensity.dominates hp hp' hz'.1.le).1
    exact hle.trans_eq (by unfold workWeight; ring)

variable {P : AngularProfile} {T k : ℕ → ℕ} {A q c : ℝ} {u : ℕ → ℝ}
  {Z : ℕ → MotionPoint → ℝ}

/-- A positive component of the stationary derivative at each late
time. It may be just one nonnegative part of the angular work. -/
structure WorkControl (P : AngularProfile) (T : ℕ → ℕ) (A q c : ℝ)
    (Z : ℕ → MotionPoint → ℝ) : Prop where
  exponent : P.p ≤ 1 / 2
  positive : 0 < c
  measurable : ∀ᶠ i in atTop, Measurable (Z i)
  nonneg : ∀ᶠ i in atTop, ∀ᵐ z ∂motionLaw P.a P.b, 0 ≤ Z i z
  finite : ∀ᶠ i in atTop, ∀ t : ℝ, (T i : ℝ) ≤ t →
    Integrable (workWeight P.α P.p t (Z i)) (motionLaw P.a P.b)
  lower : ∀ᶠ i in atTop, ∀ t : ℝ, (T i : ℝ) ≤ t →
    c * workAverage P.α P.a P.b P.p t (Z i) - A * q ^ i ≤ deriv (P.table i) t

/-- The positive work vanishes in the iterated limit, even though
the absolute table value need not be bounded. -/
theorem WorkControl.vanish (h : WorkControl P T A q c Z)
    (hm : MovingControl P T A q) (hk : Tendsto k atTop atTop)
    (ht : QuietSequence P.table T motionWindow k u) :
    Tendsto (fun ij => workAverage P.α P.a P.b P.p (u ij.2) (Z ij.1)) iteratedTail (𝓝 0) := by
  have hp' : P.p < 1 := h.exponent.trans_lt (by norm_num)
  refine hm.aperture.dissipation
    (Z := fun i s => workAverage P.α P.a P.b P.p s (Z i)) hk ht hm.potential
    (div_pos h.positive (exp_pos P.α)) ?_ ?_
  · exact h.nonneg.mono fun _ hi s _ => workAverage.nonneg P.density.pos hp' P.kernel hi s
  · filter_upwards [h.nonneg, h.finite, h.lower] with i hi hi' hl
    intro s hs v hv
    have he := workAverage.shift P.density.pos hp' P.kernel hi (hi' v (hs.trans hv.1.le))
      (show |s - v| ≤ 1 from abs_le.mpr ⟨by linarith only [hv.2], by linarith only [hv.1]⟩)
    refine le_trans (sub_le_sub ?_ le_rfl) (hl v (hs.trans hv.1.le))
    rw [div_mul_eq_mul_div, div_le_iff₀ (exp_pos P.α)]
    exact (mul_le_mul_of_nonneg_left he h.positive.le).trans_eq (by ring)

/-- The work in a bounded-density physical angle window vanishes
under the same compact radius and time tests used in the loop. -/
theorem WorkControl.physical {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {β : Ω → ℝ} {φ f : ℝ → ℝ} {χ : ℝ × ℝ → ℝ} {B C : ℝ}
    (h : WorkControl P T A q c Z) (hm : MovingControl P T A q)
    (hk : Tendsto k atTop atTop) (ht : QuietSequence P.table T motionWindow k u)
    (hd : PhysicalDensity φ χ P.a P.b B) (hw : AngleWindow μ β f C) :
    (∀ᶠ ij in iteratedTail, Integrable (Z ij.1 ∘ motionProjection β)
      (physicalLaw P.a P.b φ χ (u ij.2) μ)) ∧
    Tendsto (fun ij => ∫ z, Z ij.1 (motionProjection β z) ∂physicalLaw P.a P.b φ χ (u ij.2) μ)
      iteratedTail (𝓝 0) := by
  refine hw.work_tendsto (l := iteratedTail) (p := P.p) (α := P.α) (W := fun ij => Z ij.1) (t := fun ij => u ij.2)
    hd P.density.pos h.exponent P.kernel ?_ (h.vanish hm hk ht)
  apply eventually_curry_iff.mpr
  filter_upwards [h.measurable, h.nonneg, h.finite] with i hi hn hf
  filter_upwards [ht.time.eventually (eventually_ge_atTop (T i : ℝ))] with j hj
  exact ⟨hi, hn, hf _ hj⟩

end UniqueCFT.Selection
end
