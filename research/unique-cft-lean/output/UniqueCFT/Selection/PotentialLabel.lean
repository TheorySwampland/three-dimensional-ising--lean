module

public import UniqueCFT.Selection.PotentialPoincare
public import UniqueCFT.Selection.PotentialPhysical
import Mathlib.Tactic.Linarith

/-! Relate the radius-square Poincaré estimate to the measured time
convolution used for physical tests. Integrability at the center controls
all shifts in the compact test window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set

/-- A bounded, normalized density on the independent radius labels.
The density need not be a product. -/
structure LabelTest (χ : ℝ × ℝ → ℝ) (a b B : ℝ) : Prop where
  width : a < b
  nonneg : 0 ≤ B
  measurable : Measurable χ
  mass : (∫ z, χ z ∂labelSquare a b) = 1
  bound : ∀ᵐ z ∂labelSquare a b, |χ z| ≤ B

variable {α a b B m s r : ℝ} {χ G J : ℝ × ℝ → ℝ}

theorem labelSquare.probability (hab : a < b) : IsProbabilityMeasure (labelSquare a b) := by
  have := uniformLabel.probability hab
  unfold labelSquare
  infer_instance

theorem LabelTest.integrable (h : LabelTest χ a b B) : Integrable χ (labelSquare a b) := by
  have := labelSquare.probability h.width
  refine (integrable_const B).mono' h.measurable.aestronglyMeasurable ?_
  simpa only [Real.norm_eq_abs] using h.bound

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A product measure with reference label density and an additional
space for relative time and any other parameters. -/
def observationLaw (a b : ℝ) (ν : Measure Ω) : Measure ((ℝ × ℝ) × Ω) :=
  (labelSquare a b).prod ν

/-- Time smoothing at fixed labels. -/
def labelAverage (α : ℝ) (ν : Measure Ω) (ξ : Ω → ℝ) (H : (ℝ × ℝ) × Ω → ℝ)
    (s : ℝ) (x : ℝ × ℝ) : ℝ :=
  timeAverage α ν ξ (fun u => H (x, u)) s

/-- Centered integrability implies integrability after every unit shift. -/
theorem KernelReading.shift {μ : Measure Ω} {ξ H : Ω → ℝ} (h : KernelReading α μ ξ H m)
    (hα : 0 < α) (hs : |s| ≤ 1) :
    Integrable (fun z => timeKernel α (s - ξ z) * H z) μ := by
  apply (h.integrable.abs.const_mul (Real.exp α)).mono'
  · exact ((continuous_timeKernel α).measurable.comp
      (measurable_const.sub h.time) |>.mul h.reading).aestronglyMeasurable
  · filter_upwards with z
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (timeKernel_nonneg hα _)]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (timeKernel_shift hα hs _) (abs_nonneg _)

variable {ν : Measure Ω} [SFinite ν] {ξ : Ω → ℝ} {H : (ℝ × ℝ) × Ω → ℝ}

theorem LabelTest.bound_prod (ht : LabelTest χ a b B) (ν : Measure Ω) :
    ∀ᵐ z ∂observationLaw a b ν, |χ z.1| ≤ B :=
  Measure.quasiMeasurePreserving_fst.ae ht.bound

/-- Insert the density in the time observation, then perform the time
integral at fixed labels. -/
theorem LabelTest.average (ht : LabelTest χ a b B)
    (h : KernelReading α (observationLaw a b ν) (ξ ∘ Prod.snd) H m)
    (hα : 0 < α) (hs : |s| ≤ 1) :
    timeAverage α (observationLaw a b ν) (ξ ∘ Prod.snd) (fun z => χ z.1 * H z) s =
      ∫ x, χ x * labelAverage α ν ξ H s x ∂labelSquare a b := by
  have := labelSquare.probability ht.width
  have hw := (h.shift hα hs).bdd_mul
    (ht.measurable.comp measurable_fst).aestronglyMeasurable
    (by simpa only [Function.comp_apply, Real.norm_eq_abs] using ht.bound_prod ν :
      ∀ᵐ z ∂observationLaw a b ν, ‖(χ ∘ Prod.fst) z‖ ≤ B)
  unfold timeAverage
  have hi : Integrable (fun z => timeKernel α (s - (ξ ∘ Prod.snd) z) * (χ z.1 * H z))
      ((labelSquare a b).prod ν) :=
    hw.congr (Eventually.of_forall fun _ => mul_left_comm _ _ _)
  rw [observationLaw, integral_prod _ hi]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  unfold labelAverage timeAverage
  simp only [Function.comp_apply, mul_left_comm _ (χ x), integral_const_mul]

/-- The tested time observation differs from its reference mean by the
signed derivative integral and the two one-sided errors. -/
theorem LabelTest.deviation (ht : LabelTest χ a b B)
    (h : KernelReading α (observationLaw a b ν) (ξ ∘ Prod.snd) H m)
    (hα : 0 < α) (hs : |s| ≤ 1)
    (hg : SquareSlope (labelAverage α ν ξ H s) G J a b r) :
    |timeAverage α (observationLaw a b ν) (ξ ∘ Prod.snd) (fun z => χ z.1 * H z) s -
      timeAverage α (observationLaw a b ν) (ξ ∘ Prod.snd) H s| ≤
      B * (b - a) * ((∫ z, G z + J z ∂labelSquare a b) + 4 * r) := by
  have := labelSquare.probability ht.width
  have hi : Integrable (fun z => timeKernel α (s - (ξ ∘ Prod.snd) z) * H z)
      ((labelSquare a b).prod ν) := h.shift hα hs
  rw [ht.average h hα hs, timeAverage, observationLaw, integral_prod _ hi]
  exact hg.weighted ht.nonneg ht.integrable ht.mass ht.bound

end UniqueCFT.Selection
end
