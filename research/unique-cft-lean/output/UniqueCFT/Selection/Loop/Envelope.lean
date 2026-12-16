module

public import UniqueCFT.Selection.Loop.Prefix

/-! Weighted integrability of a signed reading between two envelopes.
Only the envelopes need a priori weighted bounds. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open Real MeasureTheory Filter

variable {α t : ℝ} {F G H : ℝ → ℝ}

theorem weighted_const (hα : 0 < α) (c t : ℝ) : Weighted α (fun _ => c) t :=
  (kernel_integrable hα).mul_const c

theorem Weighted.add (hf : Weighted α F t) (hg : Weighted α G t) :
    Weighted α (fun u => F u + G u) t := by
  simpa only [Weighted, Pi.add_def, mul_add] using Integrable.add hf hg

theorem Weighted.scale (hf : Weighted α F t) (c : ℝ) :
    Weighted α (fun u => c * F u) t := by
  unfold Weighted
  simp_rw [mul_left_comm (timeKernel α _) c]
  exact Integrable.const_mul hf c

theorem weighted_linear (hα : 0 < α) (A B : ℝ) :
    Weighted α (fun u => A + B * |u|) 0 := by
  have hm : Weighted α (fun u => |u|) 0 := by simpa [Weighted] using moment_integrable hα
  exact (weighted_const hα _ _).add (hm.scale _)

theorem weighted_between (hα : 0 < α) (hm : Measurable H)
    (hf : Weighted α F t) (hg : Weighted α G t)
    (hl : ∀ u, -F u ≤ H u) (hu : ∀ u, H u ≤ G u) : Weighted α H t := by
  unfold Weighted at *
  have hmeas : Measurable (fun v => timeKernel α v * H (t + v)) :=
    (measurable_kernel α).mul (hm.comp (measurable_const.add measurable_id))
  apply (hf.abs.add hg.abs).mono' hmeas.aestronglyMeasurable
  filter_upwards with v
  simp only [Real.norm_eq_abs, Pi.add_apply]
  have hk := timeKernel_nonneg hα v
  have h₁ := mul_le_mul_of_nonneg_left (hl (t + v)) hk
  have h₂ := mul_le_mul_of_nonneg_left (hu (t + v)) hk
  rw [mul_neg] at h₁
  apply abs_le.mpr
  constructor
  · linarith only [h₁, le_abs_self (timeKernel α v * F (t + v)),
      abs_nonneg (timeKernel α v * G (t + v))]
  · exact h₂.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))

end UniqueCFT.Selection.Loop
end
