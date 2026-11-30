module

public import Mathlib.MeasureTheory.Measure.ResolventTransform
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Energy Cauchy transform

The two boundary branches of the energy Cauchy transform are separated by the
imaginary axis in the Fourier variable. Their imaginary-part difference is the
integral of a nonnegative Poisson kernel.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace NonzeroQFT

/-- The Cauchy transform in the energy convention `E + I * q`. -/
def spectralCauchyTransform (μ : Measure ℝ) (q : ℂ) : ℂ :=
  ∫ E, ((E : ℂ) + Complex.I * q)⁻¹ ∂μ

theorem spectralCauchyTransform_eq_resolventTransform (μ : Measure ℝ) (q : ℂ) :
    spectralCauchyTransform μ q = resolventTransform μ (-(Complex.I * q)) := by
  simp [spectralCauchyTransform, resolventTransform_apply, resolvent, Ring.inverse_eq_inv]

/-- The only possible singularities occur at imaginary points in the energy support. -/
theorem spectralCauchyTransform_analyticOn {μ : Measure ℝ} [IsFiniteMeasure μ]
    {U : Set ℂ} (hU : ∀ q ∈ U, -(Complex.I * q) ∉ (algebraMap ℝ ℂ '' μ.support)) :
    AnalyticOn ℂ (spectralCauchyTransform μ) U := by
  rw [show spectralCauchyTransform μ = _ from
    funext (spectralCauchyTransform_eq_resolventTransform μ)]
  have harg : AnalyticOn ℂ (fun q : ℂ => -(Complex.I * q)) U :=
    (analyticOn_const.mul analyticOn_id).neg
  exact AnalyticOn.comp (analyticOn_resolventTransform (μ := μ)) harg hU

theorem spectralCauchyTransform_analyticOn_offAxis {μ : Measure ℝ} [IsFiniteMeasure μ] :
    AnalyticOn ℂ (spectralCauchyTransform μ) {q | q.re ≠ 0} := by
  apply spectralCauchyTransform_analyticOn
  rintro q hq ⟨E, _, hE⟩
  change q.re ≠ 0 at hq
  exact hq (by simpa [Complex.mul_im] using (congrArg Complex.im hE).symm)

/-- Density of the imaginary-part jump across the spectral axis at width `ε`. -/
def spectralJumpKernel (ε t E : ℝ) : ℝ :=
  (2 * ε) / ((E - t) ^ 2 + ε ^ 2)

theorem spectralJumpKernel_nonneg {ε : ℝ} (hε : 0 ≤ ε) (t E : ℝ) :
    0 ≤ spectralJumpKernel ε t E := by
  unfold spectralJumpKernel
  positivity

theorem integrable_spectralCauchyKernel {μ : Measure ℝ} [IsFiniteMeasure μ]
    {q : ℂ} (hq : q.re ≠ 0) : Integrable (fun E : ℝ => ((E : ℂ) + Complex.I * q)⁻¹) μ := by
  have hnot : -(Complex.I * q) ∉ algebraMap ℝ ℂ '' μ.support := by
    rintro ⟨E, _, hE⟩
    exact hq (by simpa [Complex.mul_im] using (congrArg Complex.im hE).symm)
  convert integrable_resolvent hnot using 1
  ext E : 1
  simp [resolvent, Ring.inverse_eq_inv]

private theorem spectralCauchyKernel_im (ε t E : ℝ) :
    (((E : ℂ) + Complex.I * ((ε : ℂ) + (t : ℂ) * Complex.I))⁻¹).im =
      -ε / ((E - t) ^ 2 + ε ^ 2) := by
  rw [Complex.inv_im, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im, add_mul, pow_two, sub_eq_add_neg]

private theorem spectralJumpKernel_eq_im_diff (ε t E : ℝ) :
    spectralJumpKernel ε t E =
      (((E : ℂ) + Complex.I * ((-ε : ℝ) + (t : ℂ) * Complex.I))⁻¹).im -
      (((E : ℂ) + Complex.I * ((ε : ℂ) + (t : ℂ) * Complex.I))⁻¹).im := by
  rw [spectralCauchyKernel_im, spectralCauchyKernel_im]
  simp [spectralJumpKernel, two_mul, add_div, sub_eq_add_neg, neg_div]

/-- The jump is the integral of the real, positive Poisson kernel. -/
theorem spectralCauchyTransform_jump {μ : Measure ℝ} [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    (spectralCauchyTransform μ ((-ε : ℝ) + (t : ℂ) * Complex.I) -
      spectralCauchyTransform μ ((ε : ℂ) + (t : ℂ) * Complex.I)).im =
      ∫ E, spectralJumpKernel ε t E ∂μ := by
  have hleft := integrable_spectralCauchyKernel (μ := μ)
    (q := (-ε : ℝ) + (t : ℂ) * Complex.I) (by simp [Complex.mul_re, hε.ne'])
  have hright := integrable_spectralCauchyKernel (μ := μ)
    (q := (ε : ℂ) + (t : ℂ) * Complex.I) (by simp [Complex.mul_re, hε.ne'])
  rw [Complex.sub_im, spectralCauchyTransform, spectralCauchyTransform,
    ← Complex.imCLM_apply, ← Complex.imCLM_apply,
    ← Complex.imCLM.integral_comp_comm hleft, ← Complex.imCLM.integral_comp_comm hright,
    ← integral_sub (Complex.imCLM.integrable_comp hleft) (Complex.imCLM.integrable_comp hright)]
  refine integral_congr_ae (ae_of_all _ fun E => ?_)
  exact (spectralJumpKernel_eq_im_diff ε t E).symm

theorem integrable_spectralJumpKernel {μ : Measure ℝ} [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) : Integrable (spectralJumpKernel ε t) μ := by
  have hleft := integrable_spectralCauchyKernel (μ := μ)
    (q := (-ε : ℝ) + (t : ℂ) * Complex.I) (by simp [Complex.mul_re, hε.ne'])
  have hright := integrable_spectralCauchyKernel (μ := μ)
    (q := (ε : ℂ) + (t : ℂ) * Complex.I) (by simp [Complex.mul_re, hε.ne'])
  convert (Complex.imCLM.integrable_comp hleft).sub (Complex.imCLM.integrable_comp hright) using 1
  ext E
  exact spectralJumpKernel_eq_im_diff ε t E

end NonzeroQFT
