module

public import UniqueCFT.Selection.Loop.Shift
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reverse the bounded-window estimate for a nonnegative function.
Fubini first recovers a single integrable translate. The exponential
kernel controls all other translates, including the center. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open Real Filter Set MeasureTheory

variable {α t L : ℝ} {F G : ℝ → ℝ}

private theorem window_joint (hα : 0 < α) (hm : Measurable F) (hp : ∀ s, 0 ≤ F s)
    (hi : Weighted α G t) (h : ∀ x,
      IntegrableOn (fun w => F (x+w)) (Icc 0 L) ∧ (∫ w in Icc 0 L, F (x+w)) ≤ G x) :
    Integrable (fun z : ℝ × ℝ => timeKernel α z.1 * F (t+z.2+z.1))
      (volume.prod (volume.restrict (Icc 0 L))) := by
  have he : Measurable (fun z : ℝ × ℝ => timeKernel α z.1 * F (t+z.2+z.1)) :=
    ((measurable_kernel α).comp measurable_fst).mul (hm.comp (by fun_prop))
  refine (integrable_prod_iff he.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · apply Eventually.of_forall
    intro s
    simpa only [add_right_comm t s] using Integrable.const_mul (h (t+s)).1 (timeKernel α s)
  · refine Integrable.mono_nonneg hi he.stronglyMeasurable.norm.integral_prod_right.aestronglyMeasurable
      (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    filter_upwards with s
    simp only [Real.norm_of_nonneg (mul_nonneg (timeKernel_nonneg hα _) (hp _)),
      integral_const_mul,add_right_comm t _ s]
    exact mul_le_mul_of_nonneg_left (h (t+s)).2 (timeKernel_nonneg hα _)

theorem weighted_of_window_le (hα : 0 < α) (hL : 0 < L) (hm : Measurable F)
    (hp : ∀ s, 0 ≤ F s) (hi : Weighted α G t) (h : ∀ x,
      IntegrableOn (fun w => F (x+w)) (Icc 0 L) ∧ (∫ w in Icc 0 L, F (x+w)) ≤ G x) :
    Weighted α F t ∧ smooth α F t ≤ exp (α*L) / L * smooth α G t := by
  have hj := window_joint hα hm hp hi h
  obtain ⟨w,_,hw⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Icc (0:ℝ) L) ≠ 0 by simpa using hL) hj.prod_left_ae
  have ht := Weighted.all (t := t+w) (Y := F) hw hα hm t
  refine ⟨ht,?_⟩
  have hu : (∫ w in Icc 0 L, smooth α F (t+w)) ≤ smooth α G t := by
    have he := integral_integral_swap (f := fun s w => timeKernel α s * F (t+w+s)) hj
    unfold smooth
    rw [← he]
    refine integral_mono hj.integral_prod_left hi fun s => ?_
    simp only [integral_const_mul,add_right_comm t _ s]
    exact mul_le_mul_of_nonneg_left (h (t+s)).2 (timeKernel_nonneg hα _)
  have hl := integral_mono_ae (integrable_const (smooth α F t))
    (hj.integral_prod_right.const_mul (exp (α*L))) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have hs : |-x| ≤ L := by rw [abs_neg,abs_of_nonneg hx.1]; exact hx.2
      simpa only [smooth,add_neg_cancel_right] using (ht.shift hα hm x).shift_le hα hm hp hs)
  rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left hL.le,smul_eq_mul,
    integral_const_mul] at hl
  rw [div_mul_eq_mul_div,le_div_iff₀ hL,mul_comm]
  exact hl.trans (mul_le_mul_of_nonneg_left hu (exp_pos _).le)

end UniqueCFT.Selection.Loop
end
