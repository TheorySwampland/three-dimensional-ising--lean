module

public import UniqueCFT.Conformal.ObservationBoundGaussian
public import UniqueCFT.Observation.Mixture
public import UniqueCFT.Observation.FiniteDifference
import UniqueCFT.Observation.GaussianShift

/-! Exact evaluation of the cosine under a finite Gaussian mixture, and
the resulting estimate against the likelihood contrast. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One real projection of the Gaussian report. -/
def cosineReport (v y : E) : ℝ := Real.cos ⟪v, y⟫

theorem abs_cosineReport_le_one (v y : E) : |cosineReport v y| ≤ 1 :=
  Real.abs_cos_le_one _

theorem continuous_cosineReport (v : E) : Continuous (cosineReport v) := by
  unfold cosineReport
  fun_prop

namespace Mixture

variable {Ω : Type*} [Fintype Ω]

/-- The same projection of the noiseless signal, averaged over its states. -/
def projectedCosine (p : Ω → ℝ) (S : Ω → E) (v : E) : ℝ :=
  ∑ i, p i * Real.cos ⟪v, S i⟫

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- This linear identity applies to arbitrary real weights, including
zero weights and signed differences of probability mass functions. -/
theorem expectation_cosineReport (p : Ω → ℝ) (S : Ω → E) (v : E) :
    expectation (stdGaussian E) (density p S) (cosineReport v) =
      Real.exp (-‖v‖ ^ 2 / 2) * projectedCosine p S v := by
  have hm := (continuous_cosineReport v).measurable
  have hi (i : Ω) : Integrable
      (fun y => p i * Gaussian.kernel (S i) y * cosineReport v y) (stdGaussian E) :=
    ((Gaussian.integrable_kernel (S i)).const_mul (p i)).mul_bdd hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact abs_cosineReport_le_one v y)
  simp only [expectation, density, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hi i), projectedCosine, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc]
  rw [integral_const_mul, Gaussian.integral_kernel_mul_test (S i) _ hm]
  simp only [cosineReport, inner_add_right, add_comm _ ⟪v, S i⟫]
  rw [Gaussian.integral_cos_add_inner]
  ring

/-- Both signs of the perturbation use the same report vector. -/
theorem cosine_quotient (p : Ω → ℝ) (S T : Ω → E) (v : E) (h : ℝ) :
    (expectation (stdGaussian E) (density p S) (cosineReport v) -
      expectation (stdGaussian E) (density p T) (cosineReport v)) / (2 * h) =
    Real.exp (-‖v‖ ^ 2 / 2) * ((projectedCosine p S v - projectedCosine p T v) / (2 * h)) := by
  rw [expectation_cosineReport, expectation_cosineReport, ← mul_sub, mul_div_assoc]

/-- A finite report gives the difference estimate required by a table,
with the Gaussian multiplier identified before taking any limit. -/
theorem cosine_difference_holder {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    {S T U : Ω → E} {B N L h δ : ℝ} (hh : 0 < h) (v : E)
    (ht : LogSquareBound (stdGaussian E) (density p S) (density p T)
      (B * N ^ 4 * L * h ^ (1 - δ)))
    (hu : LogSquareBound (stdGaussian E) (density p S) (density p U)
      (B * N ^ 4 * L * h ^ (1 - δ))) :
    |Real.exp (-‖v‖ ^ 2 / 2) * ((projectedCosine p T v - projectedCosine p U v) / (2 * h)) -
      logCovariance (stdGaussian E) (density p S) (density p T) (density p U)
        (cosineReport v) / (2 * h)| ≤
      4 * B ^ 2 * N ^ 8 * L ^ 2 * h ^ (1 - 2 * δ) := by
  rw [← cosine_quotient]
  exact likelihood_difference_holder (isDensity p S hp hp₁) (isDensity p T hp hp₁)
    (isDensity p U hp hp₁) ht hu (continuous_cosineReport v).measurable.aemeasurable
    (Filter.Eventually.of_forall (abs_cosineReport_le_one v)) hh

end Mixture
end UniqueCFT.Observation
end
