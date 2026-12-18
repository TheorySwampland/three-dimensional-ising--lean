module

public import UniqueCFT.Observation.GaussianShift
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation of Gaussian translation for square-integrable tests.
This extends the bounded-test calculation of GaussianStein to the unbounded
polynomial readouts required by (1.7). -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open Filter MeasureTheory ProbabilityTheory UniqueCFT.Observation.Gaussian
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem exp_inner_l2 (v : E) :
    MemLp (fun y => Real.exp ⟪v, y⟫) 2 (stdGaussian E) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  simpa only [real_inner_smul_left, two_mul, Real.exp_add, sq] using
    integrable_exp_inner ((2 : ℝ) • v)

private theorem derivative_bound {t x : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (u : ℝ) :
    ‖Real.exp (t * x) * x * u‖ ≤ (Real.exp (2 * x) + Real.exp (-(2 * x))) * |u| := by
  have hx : |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
  have htx : t * x ≤ |x| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ht)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg u)
  calc
    _ ≤ Real.exp |x| * Real.exp |x| :=
      mul_le_mul (Real.exp_le_exp.mpr htx) hx (abs_nonneg _) (Real.exp_pos _).le
    _ = Real.exp |2 * x| := by
      rw [← Real.exp_add, abs_mul (2 : ℝ) x, abs_of_pos (show (0 : ℝ) < 2 from zero_lt_two), two_mul]
    _ ≤ _ := Real.exp_abs_le _

private theorem deriv_exponential (v : E) {F : E → ℝ} (hF : Continuous F)
    (hL : MemLp F 2 (stdGaussian E)) :
    HasDerivAt (fun t : ℝ => ∫ y, Real.exp (t * ⟪v, y⟫) * F y ∂stdGaussian E)
      (∫ y, ⟪v, y⟫ * F y ∂stdGaussian E) 0 := by
  let f := fun (t : ℝ) y => Real.exp (t * ⟪v, y⟫) * F y
  let g := fun (t : ℝ) y => Real.exp (t * ⟪v, y⟫) * ⟪v, y⟫ * F y
  let b := fun y => (Real.exp (2 * ⟪v, y⟫) + Real.exp (-(2 * ⟪v, y⟫))) * |F y|
  have hi : Integrable (f 0) (stdGaussian E) := by
    simpa only [f, zero_mul, Real.exp_zero, one_mul] using hL.integrable (by norm_num)
  have hb : Integrable b (stdGaussian E) := by
    simpa only [b, real_inner_smul_left, inner_neg_left
      ] using! ((exp_inner_l2 ((2 : ℝ) • v)).add
        (exp_inner_l2 (-((2 : ℝ) • v)))).integrable_mul hL.abs
  have hd (y : E) (t : ℝ) : HasDerivAt (fun s => f s y) (g t y) t := by
    simpa only [f, g, id_eq, one_mul] using
      (((hasDerivAt_id t).mul_const ⟪v, y⟫).exp.mul_const (F y))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g)
    (Icc_mem_nhds (neg_lt_zero.mpr zero_lt_one) zero_lt_one)
    (.of_forall fun t => (show Continuous (f t) by unfold f; fun_prop).aestronglyMeasurable)
    hi (show Continuous (g 0) by unfold g; fun_prop).aestronglyMeasurable
    (.of_forall fun y _ ht => derivative_bound ht (F y)) hb
    (.of_forall fun y t _ => hd y t)
  simpa only [f, g, zero_mul, Real.exp_zero, one_mul] using h.2

/-- The directional derivative of a shifted Gaussian integral is exactly
the first noise coefficient. No derivative bound on the test is needed. -/
theorem derivative_shift (v : E) {F : E → ℝ} (hF : Continuous F)
    (hL : MemLp F 2 (stdGaussian E)) :
    HasDerivAt (fun t : ℝ => ∫ y, F (y + t • v) ∂stdGaussian E)
      (∫ y, ⟪v, y⟫ * F y ∂stdGaussian E) 0 := by
  have he (t : ℝ) : (∫ y, F (y + t • v) ∂stdGaussian E) =
      (∫ y, Real.exp (t * ⟪v, y⟫) * F y ∂stdGaussian E) /
        Real.exp (t ^ 2 * ‖v‖ ^ 2 / 2) := by
    rw [← integral_kernel_mul_test (t • v) F hF.measurable, ← integral_div]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    rw [kernel_smul, Real.exp_sub, div_mul_eq_mul_div]
  have hd : HasDerivAt (fun t : ℝ => Real.exp (t ^ 2 * ‖v‖ ^ 2 / 2)) 0 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖v‖ ^ 2)).div_const 2).exp
  rw [funext he]
  simpa using! (deriv_exponential v hF hL).fun_div hd (Real.exp_pos _).ne'

/-- The same derivative at a nonzero signal. -/
theorem derivative_at_signal (s v : E) {F : E → ℝ} (hF : Continuous F)
    (hL : MemLp (fun y => F (y + s)) 2 (stdGaussian E)) :
    HasDerivAt (fun t : ℝ => ∫ y, F (y + (s + t • v)) ∂stdGaussian E)
      (∫ y, ⟪v, y⟫ * F (y + s) ∂stdGaussian E) 0 := by
  have hc : Continuous (fun y => F (y + s)) := hF.comp (continuous_id.add continuous_const)
  simpa only [← add_assoc, add_right_comm _ _ s] using derivative_shift v hc hL

end StressTensor.Ward
end
