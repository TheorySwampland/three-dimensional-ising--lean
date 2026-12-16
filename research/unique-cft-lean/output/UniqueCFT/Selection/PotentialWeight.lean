module

public import UniqueCFT.Selection.PotentialSmoothing
import Mathlib.Tactic.Linarith

/-! Domination of compact physical tests by the time kernel times the
reference density. This step transfers a bound for angular readings to
the signed physical tests of the whole potential. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set
open scoped Topology

variable {α : ℝ} {φ : ℝ → ℝ}

theorem timeKernel_pos (hα : 0 < α) (s : ℝ) : 0 < timeKernel α s :=
  mul_pos (half_pos hα) (Real.exp_pos _)

theorem continuous_timeKernel (α : ℝ) : Continuous (timeKernel α) := by
  unfold timeKernel
  fun_prop

/-- Every compact time test used in the Green identity is bounded
in absolute value by a fixed multiple of the time kernel. -/
theorem TimeTest.dominated (h : TimeTest φ) (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |φ s| ≤ C * timeKernel α s := by
  have hc := h.smooth.continuous.div (continuous_timeKernel α)
    (fun s => (timeKernel_pos hα s).ne')
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hC' : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by norm_num))
  refine ⟨C, hC', fun s => ?_⟩
  rcases le_total (1 : ℝ) |s| with hs | hs
  · rw [(h.zero s hs).1, abs_zero]
    exact mul_nonneg hC' (timeKernel_nonneg hα s)
  · have hr := hC s (abs_le.mp hs)
    rw [Real.norm_eq_abs, Pi.div_apply, abs_div, abs_of_pos (timeKernel_pos hα s)] at hr
    exact (div_le_iff₀ (timeKernel_pos hα s)).mp hr

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {g w H K P : Ω → ℝ} {A B : ℝ}

/-- Compare two signed weighted observations to the difference between
two reference observations. The physical reading P only needs to be
measurable, since the difference estimate supplies its integrability. -/
theorem weighted_gap (hg : ∀ z, 0 ≤ g z) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw : Measurable w) (hb : ∀ᵐ z ∂μ, |w z| ≤ B * g z)
    (hH : Measurable H) (hP : Measurable P)
    (hi : Integrable (fun z => g z * H z) μ) (hj : Integrable (fun z => g z * K z) μ)
    (ha : ∀ᵐ z ∂μ, |P z - H z| ≤ A * (K z - H z)) :
    |(∫ z, w z * P z ∂μ) - (∫ z, w z * H z ∂μ)| ≤
      B * A * |(∫ z, g z * K z ∂μ) - (∫ z, g z * H z ∂μ)| := by
  have hiw : Integrable (fun z => w z * H z) μ := by
    apply (hi.abs.const_mul B).mono' (hw.mul hH).aestronglyMeasurable
    filter_upwards [hb] with z hz
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_mul, abs_of_nonneg (hg z), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  have hbound : ∀ᵐ z ∂μ, |w z * P z - w z * H z| ≤ B * A * (g z * K z - g z * H z) := by
    filter_upwards [hb, ha] with z hz hz'
    rw [← mul_sub, abs_mul, ← mul_sub, mul_mul_mul_comm B A]
    exact mul_le_mul hz hz' (abs_nonneg _) (mul_nonneg hB (hg z))
  have hsub : Integrable (fun z => w z * P z - w z * H z) μ := by
    apply ((hj.sub hi).const_mul (B * A)).mono'
      ((hw.mul hP).sub (hw.mul hH)).aestronglyMeasurable
    simpa only [Real.norm_eq_abs, Pi.sub_apply, Pi.mul_apply] using hbound
  have hip : Integrable (fun z => w z * P z) μ := by
    simpa only [Pi.add_def, sub_add_cancel] using hsub.add hiw
  have he := abs_integral_le_integral_abs.trans
    (integral_mono_ae hsub.abs ((hj.sub hi).const_mul (B * A)) hbound)
  simp only [Pi.sub_apply] at he
  rw [integral_sub hip hiw, integral_const_mul, integral_sub hj hi] at he
  exact he.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hB hA))

end UniqueCFT.Selection
end
