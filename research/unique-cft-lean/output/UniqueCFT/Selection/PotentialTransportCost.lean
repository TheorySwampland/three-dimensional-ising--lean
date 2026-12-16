module

public import UniqueCFT.Selection.PotentialJumpBound
public import UniqueCFT.Selection.PotentialMotionRate
import Mathlib.Tactic.Linarith

/-! Average the angular-line inequality over time and the two log-radius
labels, and use it in the moving derivative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Set Filter
open scoped Topology Interval

/-- The half-angle increment with the physical work density. -/
def angularJump (α a b p ε : ℝ) (U : ℝ × ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ z, workDensity p z.1 * (timeKernel α (z.2.2 - t) *
    (U (logRadii z.2) (ε * z.1) - U (logRadii z.2) (ε * (z.1 / 2)))) ∂motionLaw a b

variable {U : ℝ × ℝ → ℝ → ℝ} {p ε α a b η C : ℝ} {d : ℕ}

/-- Almost every time and pair of labels gives an admissible angular line. -/
theorem AngularBounds.reading (h : AngularBounds U a b η C d) (hε : ε ∈ Ioc 0 η) :
    ∀ᵐ z ∂radiusLaw a b, AngleReading (fun u => U (logRadii z) (ε * u)) := by
  filter_upwards [h.bound, h.mono] with z hz hm
  have hmem (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) : ε * x ∈ Ioc 0 η :=
    ⟨mul_pos hε.1 hx.1, (mul_le_of_le_one_right hε.1.le hx.2).trans hε.2⟩
  refine ⟨h.measurable.comp (measurable_const.prodMk (measurable_const.mul measurable_id')),
    ⟨C * (1 + |z.2|) ^ d, fun x hx => hz _ (hmem x hx)⟩, ?_⟩
  exact fun x hx y hy hxy => hm (hmem _ hx) (hmem _ hy) (mul_le_mul_of_nonneg_left hxy hε.1.le)

/-- Any integrable signed angular weight can be included in the joint
time and radius observation. -/
theorem AngularBounds.angular_integrable (h : AngularBounds U a b η C d)
    (hα : 0 < α) (hε : ε ∈ Ioc 0 η) (t : ℝ)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) :
    Integrable (fun z => g z.1 * (timeKernel α (z.2.2 - t) *
      U (logRadii z.2) (ε * z.1))) (motionLaw a b) := by
  have := labelSquare.probability h.width
  have hi : Integrable g (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hg
  have hw : Integrable (fun z => C * (1 + |t|) ^ d * weightedKernel α d (z.2 - t))
      (radiusLaw a b) :=
    ((weightedKernel_translate hα d t).comp_snd (labelSquare a b)).const_mul _
  apply (hi.abs.mul_prod hw).mono'
  · have hm : Measurable (fun z : MotionPoint => timeKernel α (z.2.2 - t) *
        U (logRadii z.2) (ε * z.1)) :=
      ((continuous_timeKernel α).measurable.comp
        ((measurable_snd.comp measurable_snd).sub measurable_const)).mul
        (h.measurable.comp ((measurable_logRadii.comp measurable_snd).prodMk
          (measurable_const.mul measurable_fst)))
    exact (hi.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul hm.aestronglyMeasurable
  · have hu : ∀ᵐ z ∂motionLaw a b, ∀ w ∈ Ioc 0 η,
        |U (logRadii z.2) w| ≤ C * (1 + |z.2.2|) ^ d :=
      Measure.quasiMeasurePreserving_snd.ae h.bound
    filter_upwards [motionLaw.angle a b, hu] with z hz hz'
    have hβ : ε * z.1 ∈ Ioc 0 η := ⟨mul_pos hε.1 hz.1,
      (mul_le_of_le_one_right hε.1.le hz.2).trans hε.2⟩
    have hf := (hz' _ hβ).trans
      (mul_le_mul_of_nonneg_left (polynomial_shift d z.2.2 t) h.nonneg)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (timeKernel_nonneg hα _)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_left hf (timeKernel_nonneg hα _)).trans_eq
      (by unfold weightedKernel; ring)

/-- The work-density comparison survives time and label averaging
with the same constant. -/
theorem AngularBounds.penalty_le (h : AngularBounds U a b η C d)
    (hα : 0 < α) (hp : 0 < p) (hp' : p ≤ 1 / 2) (hε : ε ∈ Ioc 0 η) (t : ℝ) :
    angularPenalty α a b p ε U t ≤ jumpConstant * angularJump α a b p ε U t := by
  have := labelSquare.probability h.width
  have : SFinite (radiusLaw a b) := by unfold radiusLaw observationLaw; infer_instance
  have hg := h.angular_integrable hα hε t
    ((workDensity.integrable hp).sub (powerDensity.angleDensity hp).integrable)
  have hi := h.angular_integrable hα hε t (workDensity.integrable hp)
  have hj := h.angular_integrable hα
    (show ε / 2 ∈ Ioc 0 η from ⟨half_pos hε.1, (half_lt_self hε.1).le.trans hε.2⟩) t
    (workDensity.integrable hp)
  have hh : Integrable (fun z => workDensity p z.1 * (timeKernel α (z.2.2 - t) *
      (U (logRadii z.2) (ε * z.1) - U (logRadii z.2) (ε * (z.1 / 2))))) (motionLaw a b) := by
    refine (hi.sub hj).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply, mul_sub, show ε / 2 * z.1 = ε * (z.1 / 2) by ring]
  unfold motionLaw at hg hh
  unfold angularPenalty angularJump motionLaw
  rw [integral_prod_symm _ hg, integral_prod_symm _ hh, ← integral_const_mul]
  apply integral_mono_ae hg.integral_prod_right (hh.integral_prod_right.const_mul jumpConstant)
  filter_upwards [h.reading hε] with z hz
  have he := mul_le_mul_of_nonneg_left (hz.penalty_bound hp hp') (timeKernel_nonneg hα (z.2 - t))
  unfold jumpCost angleJump at he
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one] at he
  simp only [mul_left_comm _ (timeKernel α _), integral_const_mul]
  exact he

/-- A lower estimate using just nearby angular readings suffices to
control the moving paths. -/
theorem MovingControl.of_jump {P : AngularProfile} {T : ℕ → ℕ} {A q : ℝ}
    (hρ : P.ρ = powerDensity P.p) (hp : P.p ≤ 1 / 2)
    (hA : 0 ≤ A) (hq : 0 ≤ q) (hq' : q < 1)
    (hl : ∀ᶠ k in atTop, ∀ i ≤ k, ∀ s : ℝ, (T k : ℝ) ≤ s → ∀ u ∈ Ioo (0 : ℝ) 1,
      -(A * q ^ i) ≤ deriv (P.read (P.aperture (i + u))) (s + u) -
        P.v * (jumpConstant *
          angularJump P.α P.a P.b P.p (P.aperture (i + u)) P.U (s + u))) :
    MovingControl P T A q := by
  refine MovingControl.of_penalty hρ hA hq hq' ?_
  filter_upwards [hl] with k hk
  intro i hi s hs u hu
  have hε : P.aperture (i + u) ∈ Ioc 0 P.η := ⟨P.positive _,
    (P.antitone (le_add_of_nonneg_right hu.1.le)).trans (P.admissible i).2⟩
  exact (hk i hi s hs u hu).trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (P.bounds.penalty_le P.kernel P.density.pos hp hε _) P.speed.le) _)

end UniqueCFT.Selection
end
