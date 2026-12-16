module

public import UniqueCFT.Selection.PotentialWedge
public import UniqueCFT.Selection.PotentialEnergy
import Mathlib.Tactic.Linarith

/-! Pass the single tested wing in the fixed-angle argument to the
full angular work of the reference profile. The fixed-angle reading
uses the physical label law first and then time smoothing. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set
open scoped Interval ENNReal

variable {α a b p B ε t : ℝ} {χ : ℝ × ℝ → ℝ}
  {W Z : MotionPoint → ℝ} {Y : ℝ → ℝ → ℝ}

/-- The work of one physical wing at normalized angle u. -/
def testedWing (α a b : ℝ) (χ : ℝ × ℝ → ℝ) (W : MotionPoint → ℝ) (u t : ℝ) : ℝ :=
  Loop.smooth α (fun s => ∫ x, W (u, x, s) ∂labelLaw a b χ) t

private theorem wing_integral (hc : LabelTest χ a b B)
    (hn : ∀ᵐ z ∂labelSquare a b, 0 ≤ χ z) {u : ℝ}
    (hi : Integrable (fun z => χ z.1 * workWeight α p t W (u, z)) (radiusLaw a b)) :
    (∫ z, χ z.1 * workWeight α p t W (u, z) ∂radiusLaw a b) =
      workDensity p u * testedWing α a b χ W u t := by
  have := labelSquare.probability hc.width
  unfold radiusLaw observationLaw at hi ⊢
  rw [integral_prod_symm _ hi, testedWing, Loop.smooth_eq, timeAverage,
    ← integral_const_mul (workDensity p u)]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  simp only [id_eq]
  rw [labelLaw, integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul,
    ← integral_const_mul (workDensity p u)]
  apply integral_congr_ae
  filter_upwards [hn] with x hx
  simp only [workWeight, ENNReal.toReal_ofReal hx, smul_eq_mul, timeKernel, abs_sub_comm s t]
  ring

/-- Comparison of the fixed-angle work average to the common reference
work. No separate angular or time integrability of the tested wing is
assumed. -/
theorem LabelTest.compare_work (hc : LabelTest χ a b B)
    (hn : ∀ᵐ z ∂labelSquare a b, 0 ≤ χ z)
    (hp : 0 < p) (hp' : p < 1) (hα : 0 < α)
    (hw : Measurable W) (hw₀ : ∀ z, 0 ≤ W z)
    (hdom : ∀ᵐ z ∂motionLaw a b, W z ≤ Z z)
    (hi : Integrable (workWeight α p t Z) (motionLaw a b))
    (heq : ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) 1), Y t (ε * u) = testedWing α a b χ W u t) :
    IntervalIntegrable (fun u => workDensity p u * Y t (ε * u)) volume 0 1 ∧
      (∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ Y t (ε * u)) ∧
      angularWork (workDensity p) Y ε t ≤ B * workAverage α a b p t Z := by
  have := labelSquare.probability hc.width
  have : SFinite (radiusLaw a b) := by unfold radiusLaw observationLaw; infer_instance
  let g := fun z : MotionPoint => χ z.2.1 * workWeight α p t W z
  have hm : Measurable g := by
    have h₁ := hc.measurable
    have h₂ := workDensity.measurable p
    have h₃ := (continuous_timeKernel α).measurable
    unfold g workWeight
    fun_prop
  have hχ : ∀ᵐ z ∂radiusLaw a b, 0 ≤ χ z.1 := Measure.quasiMeasurePreserving_fst.ae hn
  have hχ' : ∀ᵐ z ∂motionLaw a b, 0 ≤ χ z.2.1 ∧ |χ z.2.1| ≤ B :=
    Measure.quasiMeasurePreserving_snd.ae (hχ.and (hc.bound_prod volume))
  have hbound : ∀ᵐ z ∂motionLaw a b, 0 ≤ g z ∧ g z ≤ B * workWeight α p t Z z := by
    filter_upwards [motionLaw.angle a b, hχ', hdom] with z hz hc' hl
    have hv := (workDensity.dominates hp hp' hz.1.le).1
    have ht := timeKernel_nonneg hα (z.2.2 - t)
    have hnon := mul_nonneg hv (mul_nonneg ht (hw₀ z))
    refine ⟨mul_nonneg hc'.1 hnon, ?_⟩
    exact mul_le_mul ((le_abs_self _).trans hc'.2)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl ht) hv) hnon hc.nonneg
  have hg : Integrable g (motionLaw a b) := by
    apply (hi.const_mul B).mono' hm.aestronglyMeasurable
    filter_upwards [hbound] with z hz
    exact (Real.norm_eq_abs _).le.trans ((abs_of_nonneg hz.1).le.trans hz.2)
  have hle := integral_mono_ae hg (hi.const_mul B) (hbound.mono fun _ hz => hz.2)
  unfold motionLaw at hg hle
  have hcongr : (fun u => ∫ z, g (u, z) ∂radiusLaw a b) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      fun u => workDensity p u * Y t (ε * u) := by
    filter_upwards [hg.prod_right_ae, heq] with u hu hu'
    rw [hu']
    exact wing_integral hc hn hu
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (hg.integral_prod_left.congr hcongr), ?_, ?_⟩
  · rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [heq] with u hu
    rw [hu, testedWing]
    exact Loop.smooth_nonneg hα (fun _ => integral_nonneg fun _ => hw₀ _) _
  · rw [integral_prod _ hg, integral_congr_ae hcongr, integral_const_mul] at hle
    rw [angularWork, intervalIntegral.integral_of_le zero_le_one]
    exact hle

end UniqueCFT.Selection
end
