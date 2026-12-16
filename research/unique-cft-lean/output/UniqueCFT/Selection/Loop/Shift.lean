module

public import UniqueCFT.Selection.Loop.Kernel
import Mathlib.MeasureTheory.Group.Integral

/-! The exponential time average after bounded shifts. A single
integrability point suffices for every translate, including averages
over a compact family of log-radius shifts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open Real MeasureTheory Filter Set

def Weighted (α : ℝ) (Y : ℝ → ℝ) (t : ℝ) : Prop :=
  Integrable (fun v => timeKernel α v * Y (t + v))

variable {α A t s : ℝ} {Y : ℝ → ℝ}

theorem measurable_kernel (α : ℝ) : Measurable (timeKernel α) := by
  unfold timeKernel
  fun_prop

theorem Weighted.shift (h : Weighted α Y t) (hα : 0 < α) (hm : Measurable Y) (s : ℝ) :
    Weighted α Y (t + s) := by
  unfold Weighted at *
  apply ((h.comp_add_left s).abs.const_mul (exp (α * |s|))).mono'
    ((measurable_kernel α).mul (hm.comp (measurable_const.add measurable_id))).aestronglyMeasurable
  filter_upwards with v
  have hk := kernel_shift hα le_rfl (s + v) (s := s)
  rw [add_sub_cancel_left] at hk
  simp only [Pi.mul_apply, Function.comp_apply, Pi.add_apply, id_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (timeKernel_nonneg hα _), add_assoc]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)

theorem Weighted.all (h : Weighted α Y t) (hα : 0 < α) (hm : Measurable Y) (x : ℝ) :
    Weighted α Y x := by
  simpa using h.shift hα hm (x - t)

theorem smooth_nonneg (hα : 0 < α) (hp : ∀ u, 0 ≤ Y u) (t : ℝ) : 0 ≤ smooth α Y t :=
  integral_nonneg (fun _ => mul_nonneg (timeKernel_nonneg hα _) (hp _))

theorem Weighted.shift_le (h : Weighted α Y t) (hα : 0 < α) (hm : Measurable Y)
    (hp : ∀ u, 0 ≤ Y u) (hs : |s| ≤ A) :
    smooth α Y (t + s) ≤ exp (α * A) * smooth α Y t := by
  unfold smooth
  rw [← integral_const_mul, ← integral_add_left_eq_self
    (fun v => exp (α * A) * (timeKernel α v * Y (t + v))) s]
  apply integral_mono (h.shift hα hm s) ((Integrable.const_mul h (exp (α * A))).comp_add_left s)
  intro v
  have hk := kernel_shift hα hs (s + v)
  rw [add_sub_cancel_left] at hk
  simp only [add_assoc]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hk (hp _)

theorem Weighted.local_joint (h : Weighted α Y t) (hα : 0 < α) (hm : Measurable Y)
    (hp : ∀ u, 0 ≤ Y u) {a b : ℝ} (ha : -A ≤ a) (hb : b ≤ A) :
    Integrable (fun z : ℝ × ℝ => timeKernel α z.1 * Y (t + z.1 + z.2))
      (volume.prod (volume.restrict (Ioc a b))) := by
  have hmeas : Measurable (fun z : ℝ × ℝ => timeKernel α z.1 * Y (t + z.1 + z.2)) :=
    ((measurable_kernel α).comp measurable_fst).mul (hm.comp (by fun_prop))
  apply (integrable_prod_iff' hmeas.aestronglyMeasurable).mpr
  constructor
  · apply Eventually.of_forall
    intro v
    simpa only [Weighted, add_right_comm t v] using h.shift hα hm v
  · apply (integrable_const (exp (α * A) * smooth α Y t)).mono'
      (hmeas.stronglyMeasurable.norm.integral_prod_left.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hu := h.shift_le hα hm hp (abs_le.mpr ⟨ha.trans hv.1.le, hv.2.trans hb⟩)
    simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (timeKernel_nonneg hα _) (hp _)),
      add_right_comm t _ v]
    exact (abs_of_nonneg (smooth_nonneg hα hp (t + v))).le.trans hu

/-- A compact window in logarithmic time contributes only a fixed
multiple of the smoothed straight slope, including its exact length. -/
theorem Weighted.window (h : Weighted α Y t) (hα : 0 < α) (hm : Measurable Y)
    (hp : ∀ u, 0 ≤ Y u) {a b : ℝ} (hab : a ≤ b) (ha : -A ≤ a) (hb : b ≤ A) :
    Weighted α (fun u => ∫ z in a..b, Y (u + z)) t ∧
    smooth α (fun u => ∫ z in a..b, Y (u + z)) t ≤
      (b - a) * (exp (α * A) * smooth α Y t) := by
  have hi := h.local_joint hα hm hp ha hb
  constructor
  · simpa only [Weighted, intervalIntegral.integral_of_le hab, integral_const_mul] using
      hi.integral_prod_left
  · have he := integral_integral_swap
      (f := fun v z => timeKernel α v * Y (t + v + z)) hi
    simp only [integral_const_mul] at he
    unfold smooth
    simp only [intervalIntegral.integral_of_le hab]
    rw [he]
    have ht := integral_mono_ae hi.integral_prod_right
      (integrable_const (exp (α * A) * smooth α Y t)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        simpa only [smooth, add_right_comm t v] using
          h.shift_le hα hm hp (abs_le.mpr ⟨ha.trans hv.1.le, hv.2.trans hb⟩))
    rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hab), smul_eq_mul] at ht
    exact ht

end UniqueCFT.Selection.Loop
end
