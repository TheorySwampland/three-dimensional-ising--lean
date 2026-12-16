module

public import UniqueCFT.Selection.PotentialWingCost
public import UniqueCFT.Selection.PotentialWorkMoment
import Mathlib.Tactic.Ring

/-! Work at fixed radius labels. The angle is tested before the time
convolution. The order of these operations is justified by the same
absolute integral as the work on the full sample space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Set Real Filter

def wingMean (α p t : ℝ) (w : MotionPoint → ℝ) (z : ℝ × ℝ) :=
  ∫ s, ∫ u in Ioc 0 1, workWeight α p t w (u,z,s)

variable {α p t a b : ℝ} {w v : MotionPoint → ℝ}

theorem workWeight.measurable (hw : Measurable w) (α p t : ℝ) :
    Measurable (workWeight α p t w) :=
  ((workDensity.measurable _).comp measurable_fst).mul
    (((continuous_timeKernel _).measurable.comp (measurable_snd.snd.sub measurable_const)).mul hw)

theorem wingMean_integral (hab : a < b)
    (hi : Integrable (workWeight α p t w) (motionLaw a b)) :
    Integrable (wingMean α p t w) (labelSquare a b) ∧
    (∫ z, wingMean α p t w z ∂labelSquare a b) = workAverage α a b p t w := by
  have := labelSquare.probability hab
  have : SFinite (radiusLaw a b) := by unfold radiusLaw observationLaw; infer_instance
  refine ⟨hi.integral_prod_right.integral_prod_left,?_⟩
  exact ((integral_prod_symm _ hi).trans (integral_prod _ hi.integral_prod_right)).symm

theorem wingMean_nonneg (hα : 0 < α) (hp : 0 < p) (hp' : p < 1)
    (hn : ∀ z, z.1 ∈ Ioc (0:ℝ) 1 → 0 ≤ w z) (t : ℝ) (z : ℝ × ℝ) :
    0 ≤ wingMean α p t w z := by
  refine integral_nonneg fun s => integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact mul_nonneg (workDensity.dominates hp hp' hu.1.le).1
    (mul_nonneg (timeKernel_nonneg hα _) (hn _ hu))

theorem wingMean_split (hα : 0 < α) (hp : 0 < p) (hp' : p < 1) (hab : a < b)
    (hm : Measurable w) (hn : Measurable v)
    (hw : ∀ z, z.1 ∈ Ioc (0:ℝ) 1 → 0 ≤ w z)
    (hv : ∀ z, z.1 ∈ Ioc (0:ℝ) 1 → 0 ≤ v z)
    (hi : Integrable (workWeight α p t (fun z => w z + v z)) (motionLaw a b)) :
    Integrable (wingMean α p t w) (labelSquare a b) ∧
    Integrable (wingMean α p t v) (labelSquare a b) ∧
    (∫ z, wingMean α p t w z + wingMean α p t v z ∂labelSquare a b) =
      workAverage α a b p t (fun z => w z + v z) := by
  have hsum : workWeight α p t (fun z => w z + v z) =
      fun z => workWeight α p t w z + workWeight α p t v z := by
    funext z
    simp only [workWeight,mul_add]
  have h₁ : ∀ᵐ z ∂motionLaw a b, 0 ≤ workWeight α p t w z :=
    (motionLaw.angle _ _).mono fun z hz => mul_nonneg (workDensity.dominates hp hp' hz.1.le).1
      (mul_nonneg (timeKernel_nonneg hα _) (hw z hz))
  have h₂ : ∀ᵐ z ∂motionLaw a b, 0 ≤ workWeight α p t v z :=
    (motionLaw.angle _ _).mono fun z hz => mul_nonneg (workDensity.dominates hp hp' hz.1.le).1
      (mul_nonneg (timeKernel_nonneg hα _) (hv z hz))
  rw [hsum] at hi
  have hw' := hi.mono_nonneg (workWeight.measurable hm α p t).aestronglyMeasurable h₁
    (h₂.mono fun _ h => le_add_of_nonneg_right h)
  have hv' := hi.mono_nonneg (workWeight.measurable hn α p t).aestronglyMeasurable h₂
    (h₁.mono fun _ h => le_add_of_nonneg_left h)
  obtain ⟨hw₁,hw₂⟩ := wingMean_integral hab hw'
  obtain ⟨hv₁,hv₂⟩ := wingMean_integral hab hv'
  refine ⟨hw₁,hv₁,?_⟩
  rw [integral_add hw₁ hv₁,hw₂,hv₂,workAverage,workAverage,workAverage,hsum,integral_add hw' hv']

end UniqueCFT.Selection
end
