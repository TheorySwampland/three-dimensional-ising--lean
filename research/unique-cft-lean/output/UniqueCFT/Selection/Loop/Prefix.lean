module

public import UniqueCFT.Selection.Loop.Shift

/-! A nonnegative raw reading with an affine upper bound on its
cumulative integral retains that bound after time smoothing. The proof
first integrates over a bounded time interval and obtains integrability
at every time by the shift comparison. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open Real Filter Set MeasureTheory

/-- The intercept includes the whole negative-time tail. -/
structure LinearIntegral (Y : ℝ → ℝ) (A D : ℝ) : Prop where
  measurable : Measurable Y
  nonneg : ∀ t, 0 ≤ Y t
  integrable : ∀ a b, IntervalIntegrable Y volume a b
  slope : 0 ≤ D
  bound : ∀ a b, a ≤ b → (∫ t in a..b, Y t) ≤ A + D * max b 0

namespace LinearIntegral

variable {Y : ℝ → ℝ} {A D T α : ℝ}

private theorem translated (h : LinearIntegral Y A D) (hT : 0 ≤ T) (v : ℝ) :
    (∫ t in Ioc 0 T, Y (t + v)) ≤ A + D * T + D * |v| := by
  rw [← intervalIntegral.integral_of_le hT, intervalIntegral.integral_comp_add_right, zero_add]
  apply (h.bound v (T + v) (le_add_of_nonneg_left hT)).trans
  rw [add_assoc, ← mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (max_le (add_le_add le_rfl (le_abs_self v)) (add_nonneg hT (abs_nonneg v))) h.slope)

private theorem joint (h : LinearIntegral Y A D) (hα : 0 < α) (hT : 0 ≤ T) :
    Integrable (fun z : ℝ × ℝ => timeKernel α z.1 * Y (z.2 + z.1))
      (volume.prod (volume.restrict (Ioc 0 T))) := by
  have hm : Measurable (fun z : ℝ × ℝ => timeKernel α z.1 * Y (z.2 + z.1)) :=
    ((measurable_kernel α).comp measurable_fst).mul (h.measurable.comp (by fun_prop))
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · apply Eventually.of_forall
    intro v
    have hu : IntervalIntegrable (fun t => Y (t + v)) volume 0 T := by
      simpa using (h.integrable v (T + v)).comp_add_right v
    exact (hu.const_mul (timeKernel α v)).1
  · apply (((kernel_integrable hα).mul_const (A + D * T)).add
      ((moment_integrable hα).const_mul D)).mono'
        (hm.stronglyMeasurable.norm.integral_prod_right.aestronglyMeasurable)
    filter_upwards with v
    simp only [Pi.add_apply, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (timeKernel_nonneg hα _) (h.nonneg _)),
      integral_const_mul]
    rw [abs_of_nonneg (mul_nonneg (timeKernel_nonneg hα v)
      (integral_nonneg (fun _ => h.nonneg _)))]
    exact (mul_le_mul_of_nonneg_left (h.translated hT v)
      (timeKernel_nonneg hα _)).trans_eq (by ring)

/-- Smoothing is well-defined at every point, with no growth assumption
on the raw reading beyond its cumulative integral. -/
theorem weighted (h : LinearIntegral Y A D) (hα : 0 < α) (t : ℝ) : Weighted α Y t := by
  have hi := h.joint hα zero_le_one
  obtain ⟨x, _, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioc (0 : ℝ) 1) ≠ 0 by simp) hi.prod_left_ae
  exact Weighted.all (Y := Y) (t := x) hx hα h.measurable t

theorem interval (h : LinearIntegral Y A D) (hα : 0 < α) (hT : 0 ≤ T) :
    IntervalIntegrable (smooth α Y) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact (h.joint hα hT).integral_prod_right

/-- The slope of the cumulative estimate is unchanged. -/
theorem cumulative (h : LinearIntegral Y A D) (hα : 0 < α) (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, smooth α Y t) ≤
      (A + D * (∫ v, timeKernel α v * |v|)) + D * T := by
  have hi := h.joint hα hT
  have he := integral_integral_swap (f := fun v t => timeKernel α v * Y (t + v)) hi
  rw [intervalIntegral.integral_of_le hT]
  unfold smooth
  rw [← he]
  have h₁ := (kernel_integrable hα).mul_const (A + D * T)
  have h₂ := (moment_integrable hα).const_mul D
  have hb := integral_mono hi.integral_prod_left (h₁.add h₂) (by
    intro v
    simp only [Pi.add_apply, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (h.translated hT v)
      (timeKernel_nonneg hα _)).trans_eq (by ring))
  apply hb.trans_eq
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂, integral_mul_const, kernel_mass hα, integral_const_mul]
  ring

end LinearIntegral
end UniqueCFT.Selection.Loop
end
