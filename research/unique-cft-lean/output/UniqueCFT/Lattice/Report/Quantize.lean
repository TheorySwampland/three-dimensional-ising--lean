module

public import UniqueCFT.Lattice.Report.Quadrature
import Mathlib.Tactic.Linarith

/-! Finite Gaussian observations by positive quadrature. For any fixed
input the rounded likelihoods converge in first absolute moment. The
cutoff in the rounding keeps a simple Gaussian integrable majorant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Quadrature

open MeasureTheory Filter ProbabilityTheory Observation
open scoped Classical Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def approximate (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (n : ℕ) : SimpleFunc E E :=
  SimpleFunc.approxOn id measurable_id Set.univ 0 (Set.mem_univ _) n

/-- Round points which have a nearby grid point. All other points use
the origin until the grid is sufficiently fine. -/
def rounded (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (n : ℕ) : SimpleFunc E E :=
  SimpleFunc.piecewise {y | dist (approximate E n y) y < 1}
    (measurableSet_lt ((approximate E n).measurable.dist measurable_id) measurable_const)
    (approximate E n) (SimpleFunc.const E 0)

theorem rounded_tendsto (y : E) : Tendsto (fun n => rounded E n y) atTop (𝓝 y) := by
  have h : Tendsto (fun n => approximate E n y) atTop (𝓝 y) :=
    SimpleFunc.tendsto_approxOn measurable_id (Set.mem_univ (0 : E))
      (subset_closure (Set.mem_univ y))
  apply h.congr'
  filter_upwards [Metric.tendsto_nhds.mp h 1 zero_lt_one] with n hn
  rw [rounded, SimpleFunc.piecewise_apply, Set.mem_ofPred, ite_eq_left hn]

theorem rounded_kernel_le (x y : E) (n : ℕ) :
    Gaussian.kernel x (rounded E n y) ≤ Real.exp ‖x‖ * Gaussian.kernel x y + 1 := by
  rw [rounded, SimpleFunc.piecewise_apply, Set.mem_ofPred]
  split_ifs with h
  · apply le_add_of_le_of_nonneg _ zero_le_one
    have h₀ : ‖approximate E n y - y‖ ≤ 1 := (dist_eq_norm _ _).symm.le.trans h.le
    have h₁ := (real_inner_le_norm x (approximate E n y - y)).trans
      (mul_le_of_le_one_right (norm_nonneg _) h₀)
    rw [inner_sub_right] at h₁
    rw [Gaussian.kernel, Gaussian.kernel, ← Real.exp_add, Real.exp_le_exp]
    linarith only [h₁]
  · apply le_add_of_nonneg_of_le (mul_nonneg (Real.exp_pos _).le (Gaussian.kernel_pos _ _).le)
    change Gaussian.kernel x 0 ≤ 1
    rw [Gaussian.kernel, Real.exp_le_one_iff, inner_zero_right]
    linarith only [sq_nonneg ‖x‖]

/-- No moment assumption on the distribution of x is needed here. -/
theorem rounded_L1 (x : E) :
    Tendsto (fun n => ∫ y, |Gaussian.kernel x (rounded E n y) - Gaussian.kernel x y|
      ∂stdGaussian E) atTop (𝓝 0) := by
  have hi := Gaussian.integrable_kernel x
  let g := fun y => Real.exp ‖x‖ * Gaussian.kernel x y + 1 + Gaussian.kernel x y
  have hg : Integrable g (stdGaussian E) :=
    (((hi.const_mul _).add (integrable_const _)).add hi)
  have hv : (∫ _ : E, (0 : ℝ) ∂stdGaussian E) = 0 := by simp
  rw [← hv]
  refine tendsto_integral_of_dominated_convergence g (fun n =>
    (((Gaussian.continuous_kernel x).measurable.comp (rounded E n).measurable).sub
      (Gaussian.continuous_kernel x).measurable).abs.aestronglyMeasurable) hg ?_ ?_
  · intro n
    exact ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_abs]
      apply (abs_sub _ _).trans
      rw [abs_of_pos (Gaussian.kernel_pos _ _), abs_of_pos (Gaussian.kernel_pos _ _)]
      exact add_le_add_left (rounded_kernel_le x y n) _
  · exact ae_of_all _ fun y => by
      simpa only [Function.comp_apply, sub_self, abs_zero] using
        ((((Gaussian.continuous_kernel x).tendsto y).comp (rounded_tendsto y)).sub
          (tendsto_const_nhds (x := Gaussian.kernel x y))).abs

end UniqueCFT.Report.Quadrature
end
