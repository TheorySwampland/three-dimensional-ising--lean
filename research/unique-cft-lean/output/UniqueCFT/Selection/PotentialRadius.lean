module

public import UniqueCFT.Selection.PotentialTranslate
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith

/-! The time and radius representation in logarithmic variables. A single
function of the two absolute log-radii generates all shifted label
observations. Translation invariance of the time measure then supplies
the common shift identity exactly. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set
open scoped Topology

/-- Absolute log-radii obtained from the two labels and absolute log-time. -/
def logRadii (z : (ℝ × ℝ) × ℝ) : ℝ × ℝ := (z.2 + z.1.1, z.2 + z.1.2)

theorem measurable_logRadii : Measurable logRadii := by
  unfold logRadii
  fun_prop

/-- The reference measure for two labels and absolute time. -/
abbrev radiusLaw (a b : ℝ) : Measure ((ℝ × ℝ) × ℝ) :=
  observationLaw a b (volume : Measure ℝ)

/-- Potential table formed from a reading at two absolute log-radii. -/
def radiusTable (α a b : ℝ) (F : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ z, timeKernel α (z.2 - t) * F (logRadii z) ∂radiusLaw a b

/-- Time smoothing at the two fixed radius labels. -/
def radiusAverage (α : ℝ) (F : ℝ × ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ u : ℝ, timeKernel α (t - u) * F (u + z.1, u + z.2)

/-- The compact physical test of the reading centered at t. -/
def radiusTest (a b : ℝ) (φ : ℝ → ℝ) (χ F : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ z, φ (z.2 - t) * (χ z.1 * F (logRadii z)) ∂radiusLaw a b

/-- Reference integrability at a single time. -/
structure RadiusData (α a b : ℝ) (F : ℝ × ℝ → ℝ) : Prop where
  measurable : Measurable F
  integrable : Integrable (fun z => timeKernel α z.2 * F (logRadii z)) (radiusLaw a b)

variable {α a b t r : ℝ} {F : ℝ × ℝ → ℝ}

/-- The exponential kernel controls an arbitrary fixed displacement. -/
theorem timeKernel_translate (hα : 0 < α) (u t : ℝ) :
    timeKernel α (u - t) ≤ Real.exp (α * |t|) * timeKernel α u := by
  have hx : |u| - |t| ≤ |u - t| := abs_sub_abs_le_abs_sub _ _
  have he : -α * |u - t| ≤ α * |t| + -α * |u| := by
    linarith only [mul_le_mul_of_nonneg_left hx hα.le]
  unfold timeKernel
  rw [mul_left_comm (Real.exp (α * |t|)), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (half_pos hα).le

/-- All real centers are admissible, with no uniform upper bound as
the center diverges. -/
theorem RadiusData.center (h : RadiusData α a b F) (hα : 0 < α) (t : ℝ) :
    KernelReading α (radiusLaw a b) ((fun u => u - t) ∘ Prod.snd) (F ∘ logRadii)
      (radiusTable α a b F t) := by
  have hm := h.measurable.comp measurable_logRadii
  refine ⟨by fun_prop, hm, ?_, rfl⟩
  apply (h.integrable.abs.const_mul (Real.exp (α * |t|))).mono'
  · apply Measurable.aestronglyMeasurable
    have hk := (continuous_timeKernel α).measurable
    exact (hk.comp (show Measurable ((fun u => u - t) ∘ (Prod.snd : (ℝ × ℝ) × ℝ → ℝ)) by
      fun_prop)).mul hm
  · filter_upwards with z
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (timeKernel_nonneg hα _)]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (timeKernel_translate hα _ _) (abs_nonneg _)

/-- A relative displacement in the time test shifts the table center. -/
theorem radiusTable.translate (α a b : ℝ) (F : ℝ × ℝ → ℝ) (t s : ℝ) :
    timeAverage α (radiusLaw a b) ((fun u => u - t) ∘ Prod.snd) (F ∘ logRadii) s =
      radiusTable α a b F (t + s) := by
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  simp only [Function.comp_apply]
  rw [show s - (z.2 - t) = -(z.2 - (t + s)) by ring, timeKernel_neg]

theorem radiusAverage.translate (α : ℝ) (F : ℝ × ℝ → ℝ) (t s : ℝ) :
    labelAverage α volume (fun u => u - t) (F ∘ logRadii) s = radiusAverage α F (t + s) := by
  funext z
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  simp only [Function.comp_apply, logRadii]
  rw [show s - (u - t) = t + s - u by ring]

/-- Shift one label backwards as the time center advances. The other
label then shifts forwards while the time center remains fixed. -/
theorem radiusAverage.diagonal (α : ℝ) (F : ℝ × ℝ → ℝ) (t h : ℝ) (z : ℝ × ℝ) :
    radiusAverage α F (t + h) (shiftLabel h z) = radiusAverage α F t (z.1 + h, z.2) := by
  unfold radiusAverage
  rw [← integral_add_right_eq_self _ h]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  simp only [shiftLabel]
  rw [show t + h - (u + h) = t - u by ring,
    show u + h + z.1 = u + (z.1 + h) by ring,
    show u + h + (z.2 - h) = u + z.2 by ring]

/-- The radius representation supplies the full testing window once
the one-sided slice bounds are known. -/
theorem RadiusData.window (h : RadiusData α a b F) (hα : 0 < α)
    (hd : ∀ s ∈ Icc (-1 : ℝ) 1, DifferentiableAt ℝ (radiusTable α a b F) (t + s))
    (hg : ∀ s ∈ Icc (-1 : ℝ) 1, ∃ G J : ℝ × ℝ → ℝ,
      SquareSlope (radiusAverage α F (t + s)) G J a b r) :
    LabelWindow α a b r volume (fun u => u - t) (F ∘ logRadii) (radiusTable α a b F) t := by
  refine LabelWindow.of_translation hα (by fun_prop) (h.measurable.comp measurable_logRadii)
    (h.center hα t).integrable (fun s _ => radiusTable.translate _ _ _ _ _ s) hd ?_ ?_
  · intro s hs
    rw [radiusAverage.translate]
    exact hg _ hs
  · intro s _
    refine Eventually.of_forall fun u => Eventually.of_forall fun z _ => ?_
    rw [radiusAverage.translate, radiusAverage.translate, ← add_assoc, radiusAverage.diagonal]

end UniqueCFT.Selection
end
