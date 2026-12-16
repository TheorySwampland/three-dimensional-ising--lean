module

public import UniqueCFT.Selection.PotentialFixed
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith

/-! Exchange the physical-angle, radius and time averages. Uniform
polynomial growth of the raw reading provides an integrable product
majorant at each center. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set
open scoped Interval

variable {U : ℝ × ℝ → ℝ → ℝ} {F χ : ℝ × ℝ → ℝ} {ρ : ℝ → ℝ}
  {α a b η ε C B p : ℝ} {d : ℕ}

/-- Joint absolute integrability of the angular, time and radius tests
in the reference coordinates. -/
theorem AngularBounds.joint (h : AngularBounds U a b η C d)
    (hρ : AngleDensity ρ p) (hm : Measurable ρ) (hε : ε ∈ Ioc 0 η)
    (hα : 0 < α) (hc : LabelTest χ a b B) (t : ℝ) :
    Integrable (Function.uncurry (fun u z => ρ u *
      (χ z.1 * (timeKernel α (z.2 - t) * U (logRadii z) (ε * u)))))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (radiusLaw a b)) := by
  have := labelSquare.probability h.width
  have hi : Integrable (fun u => |ρ u|) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hρ.integrable.abs
  have hw : Integrable
      (fun z => B * (C * (1 + |t|) ^ d * weightedKernel α d (z.2 - t))) (radiusLaw a b) :=
    (((weightedKernel_translate hα d t).comp_snd (labelSquare a b)).const_mul _).const_mul B
  apply (hi.mul_prod hw).mono'
  · apply Measurable.aestronglyMeasurable
    have hU := h.measurable
    have hχ := hc.measurable
    have hk := (continuous_timeKernel α).measurable
    have hR := measurable_logRadii
    have harg : Measurable (fun x : ℝ × ((ℝ × ℝ) × ℝ) => U (logRadii x.2) (ε * x.1)) :=
      hU.comp ((hR.comp measurable_snd).prodMk (measurable_const.mul measurable_fst))
    unfold Function.uncurry
    fun_prop
  · have hmem : ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) 1), u ∈ Ioc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioc
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmem,
      Measure.quasiMeasurePreserving_snd.ae h.bound,
      Measure.quasiMeasurePreserving_snd.ae (hc.bound_prod (volume : Measure ℝ))]
      with x hu hz hχ
    have hβ : ε * x.1 ∈ Ioc 0 η := ⟨mul_pos hε.1 hu.1,
      (mul_le_of_le_one_right hε.1.le hu.2).trans hε.2⟩
    have hf := (hz _ hβ).trans (mul_le_mul_of_nonneg_left
      (polynomial_shift d x.2.2 t) h.nonneg)
    simp only [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_of_nonneg (timeKernel_nonneg hα _)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul hχ ?_
      (mul_nonneg (timeKernel_nonneg hα _) (abs_nonneg _)) hc.nonneg) (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_left hf (timeKernel_nonneg hα _)).trans_eq ?_
    unfold weightedKernel
    ring

/-- The fixed-angle estimate obtained with the radius measure first
can be averaged with the original angular density. -/
theorem AngularBounds.fubini (h : AngularBounds U a b η C d)
    (hρ : AngleDensity ρ p) (hm : Measurable ρ) (hε : ε ∈ Ioc 0 η)
    (hα : 0 < α) (hc : LabelTest χ a b B) (hn : ∀ᵐ z ∂labelSquare a b, 0 ≤ χ z)
    (t : ℝ) :
    IntervalIntegrable (fun u => ρ u * fixedAngle α a b χ U t (ε * u)) volume 0 1 ∧
    (∫ u in (0 : ℝ)..1, ρ u * fixedAngle α a b χ U t (ε * u)) =
      weightedTable α a b χ (angularAt ρ U ε) t := by
  have := labelSquare.probability h.width
  have : SFinite (radiusLaw a b) := by unfold radiusLaw observationLaw; infer_instance
  let f (u : ℝ) (z : (ℝ × ℝ) × ℝ) :=
    ρ u * (χ z.1 * (timeKernel α (z.2 - t) * U (logRadii z) (ε * u)))
  let σ := volume.restrict (Ioc (0 : ℝ) 1)
  have hi : Integrable (Function.uncurry f) (σ.prod (radiusLaw a b)) :=
    h.joint hρ hm hε hα hc t
  have he : (fun u => ∫ z, f u z ∂radiusLaw a b) =ᵐ[σ]
      fun u => ρ u * fixedAngle α a b χ U t (ε * u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hβ : ε * u ∈ Ioc 0 η := ⟨mul_pos hε.1 hu.1,
      (mul_le_of_le_one_right hε.1.le hu.2).trans hε.2⟩
    have hr := ((h.fixed hβ).data hα).weighted_smooth hα hc hn t
    unfold f
    rw [integral_const_mul]
    exact congrArg (ρ u * ·) hr
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hi.integral_prod_left.congr he
  · rw [intervalIntegral.integral_of_le zero_le_one]
    refine (integral_congr_ae he).symm.trans ((integral_integral_swap hi).trans ?_)
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    unfold f angularAt angleAverage
    simp only [intervalIntegral.integral_of_le zero_le_one, σ,
      mul_left_comm (ρ _) (χ _), mul_left_comm (ρ _) (timeKernel α _), integral_const_mul]

end UniqueCFT.Selection
end
