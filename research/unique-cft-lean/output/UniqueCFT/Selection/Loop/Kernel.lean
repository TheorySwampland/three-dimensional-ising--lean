module

public import UniqueCFT.Selection.PotentialSmoothing
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral

/-! Time convolution on the raw logarithmic slope. The kernel has unit
mass, finite first moment and a uniform comparison under bounded shifts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Real Set

variable {α A : ℝ}

private theorem right_eq (α : ℝ) :
    EqOn (timeKernel α) (fun x => α / 2 * exp (-α * x)) (Ioi 0) := by
  intro x hx
  simp only [timeKernel, abs_of_pos (show 0 < x from hx)]

private theorem left_eq (α : ℝ) :
    EqOn (timeKernel α) (fun x => α / 2 * exp (α * x)) (Iic 0) := by
  intro x hx
  simp only [timeKernel, abs_of_nonpos (show x ≤ 0 from hx), neg_mul_neg]

theorem kernel_integrable (hα : 0 < α) : Integrable (timeKernel α) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic hα 0).const_mul (α / 2)) (left_eq α).symm measurableSet_Iic,
    IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hα) 0).const_mul (α / 2))
      (right_eq α).symm measurableSet_Ioi⟩

theorem kernel_mass (hα : 0 < α) : (∫ x, timeKernel α x) = 1 := by
  rw [← integral_add_compl measurableSet_Iic (kernel_integrable hα), compl_Iic,
    setIntegral_congr_fun measurableSet_Iic (left_eq α),
    setIntegral_congr_fun measurableSet_Ioi (right_eq α), integral_const_mul, integral_const_mul,
    integral_exp_mul_Iic hα, integral_exp_mul_Ioi (neg_neg_of_pos hα)]
  simp only [mul_zero, exp_zero]
  field_simp
  ring

theorem kernel_shift (hα : 0 < α) {s : ℝ} (hs : |s| ≤ A) (v : ℝ) :
    timeKernel α (v - s) ≤ exp (α * A) * timeKernel α v := by
  have hu : -α * |v - s| ≤ α * A + -α * |v| := by
    linarith only [mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub v s) hα.le,
      mul_le_mul_of_nonneg_left hs hα.le]
  unfold timeKernel
  rw [mul_left_comm (exp _), ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hu) (half_pos hα).le

/-- A slower exponential dominates the first moment. -/
theorem moment_bound (hα : 0 < α) (x : ℝ) :
    timeKernel α x * |x| ≤ (4 / α) * timeKernel (α / 2) x := by
  have hh : α / 2 * |x| ≤ exp (α / 2 * |x|) := by
    linarith only [add_one_le_exp (α / 2 * |x|)]
  unfold timeKernel
  rw [mul_right_comm]
  apply (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans_eq
  rw [← exp_add, show α / 2 * |x| + -α * |x| = -(α / 2) * |x| by ring]
  field_simp
  ring

theorem moment_integrable (hα : 0 < α) : Integrable (fun x => timeKernel α x * |x|) := by
  apply ((kernel_integrable (half_pos hα)).const_mul (4 / α)).mono' (by
    unfold timeKernel
    exact (by fun_prop : Measurable _).aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (timeKernel_nonneg hα _) (abs_nonneg _))]
  exact moment_bound hα x

/-- Convolution written in translation coordinates. -/
def smooth (α : ℝ) (Y : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ v, timeKernel α v * Y (t + v)

theorem smooth_eq (α : ℝ) (Y : ℝ → ℝ) (t : ℝ) :
    smooth α Y t = timeAverage α volume id Y t := by
  rw [timeAverage, ← integral_add_left_eq_self _ t, smooth]
  simp only [id_eq, timeKernel, sub_add_cancel_left, abs_neg]

end UniqueCFT.Selection.Loop
end
