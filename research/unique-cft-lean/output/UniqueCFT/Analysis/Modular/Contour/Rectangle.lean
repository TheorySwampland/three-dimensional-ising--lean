module

public import UniqueCFT.Analysis.Modular.Contour.Side
public import UniqueCFT.Analysis.Modular.Contour.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The rectangular contour identity for any entire function bounded on
the strip. The pole contribution is evaluated by the real kernel mass. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Contour

open Complex MeasureTheory Filter Set
open scoped Real Topology

variable {f : ℂ → ℂ} {M : ℝ}

theorem regular_rectangle (hf : Differentiable ℂ f) (r : ℝ) :
    (∫ u : ℝ in -r..r, regular f (u - π * I)) -
    (∫ u : ℝ in -r..r, regular f (u + π * I)) +
    I • (∫ y : ℝ in -π..π, regular f (r + y * I)) -
    I • (∫ y : ℝ in -π..π, regular f (-r + y * I)) = 0 := by
  have hd : DifferentiableOn ℂ (regular f) (uIcc (-r) r ×ℂ uIcc (-π) π) := by
    intro w hw
    have hy := (mem_reProdIm.mp hw).2
    rw [uIcc_of_le (by linarith [Real.pi_pos] : -π ≤ π)] at hy
    exact (regular_differentiable hf (abs_le.mpr hy)).differentiableWithinAt
  simpa only [ofReal_neg, neg_mul, ← sub_eq_add_neg] using
    integral_boundary_rect_eq_zero_of_differentiableOn (regular f) ⟨-r, -π⟩ ⟨r, π⟩ hd

theorem regular_shift (hf : Differentiable ℂ f)
    (hb : ∀ z : ℂ, |z.im| ≤ π → ‖f z‖ ≤ M)
    (hl : Integrable (fun u : ℝ => regular f (u - π * I)))
    (hu : Integrable (fun u : ℝ => regular f (u + π * I))) :
    (∫ u : ℝ, regular f (u - π * I)) = ∫ u : ℝ, regular f (u + π * I) := by
  have h₁ := intervalIntegral_tendsto_integral hl tendsto_neg_atTop_atBot tendsto_id
  have h₂ := intervalIntegral_tendsto_integral hu tendsto_neg_atTop_atBot tendsto_id
  have hr := side_tendsto_zero (u := id) hb tendsto_abs_atTop_atTop
  have hs := side_tendsto_zero (u := Neg.neg) hb
    (tendsto_abs_atBot_atTop.comp tendsto_neg_atTop_atBot)
  have h := ((h₁.sub h₂).add (hr.const_smul I)).sub (hs.const_smul I)
  simp only [id_eq, ofReal_neg, regular_rectangle hf, smul_zero, add_zero, sub_zero] at h
  exact sub_eq_zero.mp (tendsto_nhds_unique h tendsto_const_nhds)

theorem trace_integrable (hf : Differentiable ℂ f)
    (hb : ∀ z : ℂ, |z.im| ≤ π → ‖f z‖ ≤ M)
    {w : ℂ} (hw : |w.im| ≤ π) :
    Integrable (fun u : ℝ => f (u + w) * (k u : ℂ)) := by
  refine k_integrable.ofReal.bdd_mul (c := M)
    (hf.continuous.comp (continuous_ofReal.add continuous_const)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun u => hb _ (by simpa using hw)

/-- A single pole in the strip yields the sum of the two boundary traces.
No decay is required of the input function along the real axis. -/
theorem integral_pair (hf : Differentiable ℂ f)
    (hb : ∀ z : ℂ, |z.im| ≤ π → ‖f z‖ ≤ M) :
    (∫ u : ℝ, (f (u + π * I) + f (u - π * I)) * (k u : ℂ)) = 2 * π * f 0 := by
  have hu := trace_integrable hf hb (w := π * I) (by simp [abs_of_pos Real.pi_pos])
  have hl : Integrable (fun u : ℝ => f (u - π * I) * (k u : ℂ)) := by
    simpa only [sub_eq_add_neg] using
      trace_integrable hf hb (w := -(π * I)) (by simp [abs_of_pos Real.pi_pos])
  have hc : Integrable (fun u : ℝ => f 0 * (k u : ℂ)) := k_integrable.ofReal.const_mul _
  have h := regular_shift hf hb (by
    simp_rw [regular_lower, sub_mul]
    exact (hl.sub hc).const_mul _) (by
    simp_rw [regular_upper, sub_mul]
    exact (hu.sub hc).const_mul _)
  simp_rw [regular_lower, regular_upper, sub_mul] at h
  rw [integral_const_mul, integral_const_mul, integral_sub hl hc, integral_sub hu hc,
    integral_const_mul, integral_complex_ofReal, integral_k] at h
  simp_rw [add_mul]
  rw [integral_add hu hl]
  apply mul_left_cancel₀ I_ne_zero
  linear_combination h

end UniqueCFT.Modular.Contour
end
