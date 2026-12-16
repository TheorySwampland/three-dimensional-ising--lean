module

public import UniqueCFT.Observation.Entropy
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.Ring

/-! A finite-dimensional Gaussian observation on a real inner product space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gaussian

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Likelihood ratio for a deterministic signal in standard Gaussian noise. -/
def kernel (v y : E) : ℝ := Real.exp (⟪v, y⟫ - ‖v‖ ^ 2 / 2)

theorem kernel_pos (v y : E) : 0 < kernel v y := Real.exp_pos _

theorem continuous_kernel (v : E) : Continuous (kernel v) := by
  unfold kernel
  fun_prop

@[simp] theorem kernel_zero (y : E) : kernel 0 y = 1 := by simp [kernel]

/-- The two replicas may have different signal directions. -/
theorem kernel_mul (v w y : E) :
    kernel v y * kernel w y = Real.exp ⟪v, w⟫ * kernel (v + w) y := by
  unfold kernel
  rw [← Real.exp_add, ← Real.exp_add, inner_add_left, norm_add_sq_real]
  congr 1
  ring

theorem kernel_smul (t : ℝ) (v y : E) :
    kernel (t • v) y = Real.exp (t * ⟪v, y⟫ - t ^ 2 * ‖v‖ ^ 2 / 2) := by
  rw [kernel, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The one-dimensional Gaussian projection, including the zero direction. -/
theorem hasLaw_inner (v : E) :
    HasLaw (fun y => ⟪v, y⟫) (gaussianReal 0 (‖v‖ ^ 2).toNNReal) (stdGaussian E) := by
  refine ⟨by fun_prop, ?_⟩
  change (stdGaussian E).map (innerSL ℝ v) = _
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm]

theorem mgf_inner (v : E) (t : ℝ) :
    mgf (fun y => ⟪v, y⟫) (stdGaussian E) t = Real.exp (‖v‖ ^ 2 * t ^ 2 / 2) := by
  rw [mgf_gaussianReal (hasLaw_inner v), Real.coe_toNNReal _ (sq_nonneg _), zero_mul, zero_add]

theorem integrable_exp_inner (v : E) :
    Integrable (fun y => Real.exp ⟪v, y⟫) (stdGaussian E) := by
  have h : 0 < mgf (fun y => ⟪v, y⟫) (stdGaussian E) 1 := by
    rw [mgf_inner]
    exact Real.exp_pos _
  simpa only [one_mul] using mgf_pos_iff.mp h

theorem integral_exp_inner (v : E) :
    (∫ y, Real.exp ⟪v, y⟫ ∂stdGaussian E) = Real.exp (‖v‖ ^ 2 / 2) := by
  simpa only [mgf, one_mul, one_pow, mul_one] using mgf_inner v 1

theorem integrable_kernel (v : E) : Integrable (kernel v) (stdGaussian E) := by
  unfold kernel
  simp only [Real.exp_sub]
  exact (integrable_exp_inner v).div_const _

theorem integral_kernel (v : E) : (∫ y, kernel v y ∂stdGaussian E) = 1 := by
  simp only [kernel, Real.exp_sub]
  rw [integral_div, integral_exp_inner, div_self (Real.exp_pos _).ne']

theorem isDensity_kernel (v : E) : IsDensity (stdGaussian E) (kernel v) :=
  ⟨Filter.Eventually.of_forall (kernel_pos v), integrable_kernel v, integral_kernel v⟩

theorem integrable_kernel_mul (v w : E) :
    Integrable (fun y => kernel v y * kernel w y) (stdGaussian E) := by
  simp only [kernel_mul]
  exact (integrable_kernel _).const_mul _

theorem integral_kernel_mul (v w : E) :
    (∫ y, kernel v y * kernel w y ∂stdGaussian E) = Real.exp ⟪v, w⟫ := by
  simp only [kernel_mul, integral_const_mul, integral_kernel, mul_one]

end UniqueCFT.Observation.Gaussian
end
