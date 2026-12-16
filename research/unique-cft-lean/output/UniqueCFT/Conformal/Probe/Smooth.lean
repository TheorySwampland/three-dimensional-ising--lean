module

public import UniqueCFT.Conformal.Probe.Window
import Mathlib.Tactic.Abel

/-! Differentiating a spatial kernel under a smooth compactly supported
test. Both the derivative and the lattice difference can be put on the
test; this avoids any assumption that a microscopic kernel has Sobolev
derivatives at cell boundaries. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped Convolution

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    {μ : Measure X} [IsAddHaarMeasure μ] (φ : ContDiffBump (0 : X)) {f : X → ℝ}

theorem smooth_differentiable (hf : LocallyIntegrable f μ) :
    Differentiable ℝ (smooth μ φ f) := fun x =>
  (φ.hasCompactSupport_normed.hasFDerivAt_convolution_left (lsmul ℝ ℝ)
    φ.contDiff_normed hf x).differentiableAt

/-- Tests in the translated coordinates of the kernel. -/
theorem smooth_derivative (hf : LocallyIntegrable f μ) (x a : X) :
    Integrable (fun y => fderiv ℝ (φ.normed μ) (x - y) a * f y) μ ∧
    fderiv ℝ (smooth μ φ f) x a =
      ∫ y, fderiv ℝ (φ.normed μ) (x - y) a * f y ∂μ := by
  have hK : ContDiff ℝ 1 (φ.normed μ) := φ.contDiff_normed
  have h := φ.hasCompactSupport_normed.hasFDerivAt_convolution_left
    (lsmul ℝ ℝ) hK hf x
  have hi := ((φ.hasCompactSupport_normed.fderiv ℝ).convolutionExists_left
    ((lsmul ℝ ℝ).precompL X) (hK.continuous_fderiv one_ne_zero) hf x).integrable_swap
  refine ⟨(apply ℝ ℝ a).integrable_comp hi, ?_⟩
  rw [smooth, h.fderiv, convolution_eq_swap, ContinuousLinearMap.integral_apply hi]
  rfl

theorem smooth_centered (hf : LocallyIntegrable f μ) (h : ℝ) (x a : X) :
    Integrable (fun y => centered h a (φ.normed μ) (x - y) * f y) μ ∧
    centered h a (smooth μ φ f) x =
      ∫ y, centered h a (φ.normed μ) (x - y) * f y ∂μ := by
  have hi (w : X) : Integrable (fun y => φ.normed μ (w - y) * f y) μ :=
    (φ.hasCompactSupport_normed.convolutionExists_left
      (lsmul ℝ ℝ) φ.continuous_normed hf w).integrable_swap
  have he : (fun y => centered h a (φ.normed μ) (x - y) * f y) =
      fun y => (φ.normed μ (x + h • a - y) * f y -
        φ.normed μ (x - h • a - y) * f y) / (2 * h) := by
    funext y
    rw [centered, div_mul_eq_mul_div, sub_mul, add_sub_right_comm,
      sub_right_comm x y (h • a)]
  rw [he]
  refine ⟨((hi _).sub' (hi _)).div_const _, ?_⟩
  rw [integral_div, integral_sub (hi _) (hi _), centered, smooth,
    convolution_eq_swap, convolution_eq_swap]
  rfl

theorem centered_shift_integrable (hf : LocallyIntegrable f μ) (h : ℝ) (x a : X) :
    Integrable (fun z => centered h a f (x - z)) (shiftLaw μ φ) := by
  have hi := ((integrable_shift φ hf (x + h • a)).sub'
    (integrable_shift φ hf (x - h • a))).div_const (2 * h)
  simpa only [centered, add_sub_right_comm x (h • a),
    sub_right_comm x (h • a)] using hi

end UniqueCFT.Probe
end
