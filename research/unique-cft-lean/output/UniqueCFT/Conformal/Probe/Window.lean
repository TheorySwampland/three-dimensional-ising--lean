module

public import UniqueCFT.Conformal.Probe.Centered
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A compact smooth probability window on the finite position space.
Both the window radius and the position dimension are independent of
the microscopic lattice in each application. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory MeasureTheory.Measure Metric Set ContinuousLinearMap
open scoped Convolution

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    (μ : Measure X) [IsAddHaarMeasure μ] (φ : ContDiffBump (0 : X))

/-- Probability law of a single translation of the whole configuration. -/
def shiftLaw : Measure X := μ.withDensity (fun z => ENNReal.ofReal (φ.normed μ z))

instance shiftLaw_probability : IsProbabilityMeasure (shiftLaw μ φ) := by
  constructor
  rw [shiftLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed
      (ae_of_all _ φ.nonneg_normed), φ.integral_normed, ENNReal.ofReal_one]

theorem integral_shiftLaw (F : X → ℝ) :
    (∫ z, F z ∂shiftLaw μ φ) = ∫ z, φ.normed μ z * F z ∂μ := by
  rw [shiftLaw, integral_withDensity_eq_integral_toReal_smul₀
    φ.integrable_normed.aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (φ.nonneg_normed _), smul_eq_mul]

theorem integrable_shiftLaw (F : X → ℝ) :
    Integrable F (shiftLaw μ φ) ↔ Integrable (fun z => φ.normed μ z * F z) μ := by
  rw [shiftLaw, integrable_withDensity_iff_integrable_smul₀'
    φ.integrable_normed.aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (φ.nonneg_normed _), smul_eq_mul]

theorem shiftLaw_ae : ∀ᵐ z ∂shiftLaw μ φ, ‖z‖ < φ.rOut := by
  apply (ae_withDensity_iff φ.continuous_normed.measurable.ennreal_ofReal).mpr
  refine ae_of_all _ fun z hz => ?_
  have hn : φ.normed μ z ≠ 0 := fun h => hz (by rw [h, ENNReal.ofReal_zero])
  change z ∈ Function.support (φ.normed μ) at hn
  simpa only [φ.support_normed_eq, mem_ball, dist_zero_right] using hn

/-- The spatial kernel under the smooth test. -/
def smooth (f : X → ℝ) : X → ℝ :=
  (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f : X → ℝ)

theorem smooth_eq (f : X → ℝ) (x : X) :
    smooth μ φ f x = ∫ z, f (x - z) ∂shiftLaw μ φ := by
  rw [integral_shiftLaw]
  rfl

variable {μ} {f : X → ℝ}

theorem integrable_shift (hf : LocallyIntegrable f μ) (x : X) :
    Integrable (fun z => f (x - z)) (shiftLaw μ φ) := by
  rw [integrable_shiftLaw]
  exact φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
    φ.continuous_normed hf x

theorem smooth_close (hf : AEStronglyMeasurable f μ) {x : X} {ε : ℝ}
    (h : ∀ y ∈ ball x φ.rOut, |f y - f x| ≤ ε) : |smooth μ φ f x - f x| ≤ ε := by
  simpa only [smooth, Real.dist_eq] using ContDiffBump.dist_normed_convolution_le
    (φ := φ) (x₀ := x) hf (fun y hy => by simpa only [Real.dist_eq] using h y hy)

/-- The spatial translation average commutes exactly with a centered
lattice difference, even when the unsmoothed kernel is discontinuous. -/
theorem centered_smooth (hf : LocallyIntegrable f μ) (h : ℝ) (a x : X) :
    centered h a (smooth μ φ f) x =
      ∫ z, centered h a f (x - z) ∂shiftLaw μ φ := by
  rw [centered, smooth_eq, smooth_eq,
    ← integral_sub (integrable_shift φ hf _) (integrable_shift φ hf _), ← integral_div]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only [centered]
  rw [add_sub_right_comm, sub_right_comm x (h • a) z]

end UniqueCFT.Probe
end
