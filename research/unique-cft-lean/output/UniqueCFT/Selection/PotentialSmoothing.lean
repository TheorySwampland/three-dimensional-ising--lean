module

public import UniqueCFT.Selection.PotentialGreen
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! Recover a compact test of a raw potential from its exponential
convolution. Additional parameters, for instance the two radius labels,
can be included in the underlying measure. Only weighted integrability
at the center of the observation window is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Set
open scoped Interval

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {α : ℝ} {φ : ℝ → ℝ} {ξ H : Ω → ℝ}

/-- The potential H is smoothed only in time. The function ξ records
time relative to the chosen observation center. -/
def timeAverage (α : ℝ) (μ : Measure Ω) (ξ H : Ω → ℝ) (s : ℝ) : ℝ :=
  ∫ z, timeKernel α (s - ξ z) * H z ∂μ

theorem timeKernel_nonneg (hα : 0 < α) (s : ℝ) : 0 ≤ timeKernel α s :=
  mul_nonneg (half_pos hα).le (Real.exp_pos _).le

/-- Time shifts of at most one change the kernel by a bounded factor. -/
theorem timeKernel_shift (hα : 0 < α) {s : ℝ} (hs : |s| ≤ 1) (y : ℝ) :
    timeKernel α (s - y) ≤ Real.exp α * timeKernel α y := by
  have ht : |y| - |s| ≤ |s - y| := by
    rw [abs_sub_comm s y]
    exact abs_sub_abs_le_abs_sub _ _
  have hle : -α * |s - y| ≤ α + -α * |y| := by
    linarith only [mul_le_mul_of_nonneg_left ht hα.le, mul_le_mul_of_nonneg_left hs hα.le]
  unfold timeKernel
  rw [mul_left_comm (Real.exp α), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (half_pos hα).le

/-- Joint integrability needed for interchanging the compact test with
the potential observation. The inner density H can have either sign. -/
theorem integrable_time_test (hα : 0 < α) {w : ℝ → ℝ} (hw : Continuous w)
    (hξ : Measurable ξ) (hH : Measurable H)
    (hi : Integrable (fun z => timeKernel α (ξ z) * H z) μ) :
    Integrable (Function.uncurry (fun s z => w s * (timeKernel α (s - ξ z) * H z)))
      ((volume.restrict (Ioc (-1 : ℝ) 1)).prod μ) := by
  let ν : Measure ℝ := volume.restrict (Ioc (-1 : ℝ) 1)
  have hw' : Integrable (fun s => |w s| * Real.exp α) ν :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
      ((hw.abs.mul continuous_const).intervalIntegrable _ _)
  refine (hw'.mul_prod hi.abs).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold Function.uncurry timeKernel
    have hm := hw.measurable
    fun_prop
  · have hmem : ∀ᵐ x : ℝ × Ω ∂ν.prod μ, x.1 ∈ Ioc (-1 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hmem] with x hx
    have hs := abs_le.mpr ⟨hx.1.le, hx.2⟩
    simp only [Function.uncurry, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (timeKernel_nonneg hα _)]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (timeKernel_shift hα hs (ξ x.2)) (abs_nonneg _)).trans_eq
        (mul_assoc _ _ _)) (abs_nonneg _)

variable [SFinite μ]

/-- The product of the corrected time test and the smoothed potential is
integrable on the test interval. -/
theorem TimeTest.integrable_average (h : TimeTest φ) (hα : 0 < α)
    (hξ : Measurable ξ) (hH : Measurable H)
    (hi : Integrable (fun z => timeKernel α (ξ z) * H z) μ) :
    IntervalIntegrable (fun s => correctedTest α φ s * timeAverage α μ ξ H s)
      volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hl := (integrable_time_test hα (h.continuous_corrected α) hξ hH hi).integral_prod_left
  simpa only [IntegrableOn, Function.uncurry, timeAverage, integral_const_mul] using hl

/-- Recover the unsmoothed compact time test by a signed correction to
the testing function. No derivative of the unsmoothed H is used. -/
theorem TimeTest.unsmooth (h : TimeTest φ) (hα : 0 < α)
    (hξ : Measurable ξ) (hH : Measurable H)
    (hi : Integrable (fun z => timeKernel α (ξ z) * H z) μ) :
    (∫ s in (-1 : ℝ)..1, correctedTest α φ s * timeAverage α μ ξ H s) =
      ∫ z, φ (ξ z) * H z ∂μ := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hswap := integral_integral_swap (integrable_time_test hα (h.continuous_corrected α) hξ hH hi)
  rw [intervalIntegral.integral_of_le hle]
  refine Eq.trans ?_ (hswap.trans ?_)
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun s => (integral_const_mul _ _).symm
  · apply integral_congr_ae
    refine Filter.Eventually.of_forall fun z => ?_
    simp_rw [← mul_assoc]
    rw [integral_mul_const, ← intervalIntegral.integral_of_le hle, h.green hα]

end UniqueCFT.Selection
end
