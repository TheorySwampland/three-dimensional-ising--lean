module

public import UniqueCFT.Lattice.Transfer.Gaussian
import Mathlib.Tactic.Linarith

/-! Uniform continuity for bounded functions smoothed by a Gaussian shift.
The test can vary with the lattice spacing. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory ProbabilityTheory Filter Observation.Gaussian
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def shiftDistance (x z : E) : ℝ :=
  ∫ y, |kernel x y - kernel z y| ∂stdGaussian E

omit [BorelSpace E] in
theorem shiftDistance_nonneg (x z : E) : 0 ≤ shiftDistance x z :=
  integral_nonneg fun _ => abs_nonneg _

theorem shiftDistance_tendsto {x : ℕ → E} {z : E} (hx : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun n => shiftDistance (x n) z) atTop (𝓝 0) := by
  let d (n : ℕ) (y : E) := min (kernel (x n) y) (kernel z y)
  have hm (n : ℕ) : AEStronglyMeasurable (d n) (stdGaussian E) :=
    ((continuous_kernel _).min (continuous_kernel _)).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ y ∂stdGaussian E, ‖d n y‖ ≤ kernel z y := by
    refine ae_of_all _ fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (kernel_pos _ _).le (kernel_pos _ _).le)]
    exact min_le_right _ _
  have ht : ∀ᵐ y ∂stdGaussian E, Tendsto (fun n => d n y) atTop (𝓝 (kernel z y)) := by
    refine ae_of_all _ fun y => ?_
    simpa only [min_self, Function.comp_apply, d] using (((continuous_shift_kernel y).tendsto z).comp hx).min
      (tendsto_const_nhds (x := kernel z y))
  have hi := tendsto_integral_of_dominated_convergence (kernel z) hm (integrable_kernel z) hb ht
  rw [integral_kernel] at hi
  have hv := (tendsto_const_nhds (x := (2 : ℝ))).sub (hi.const_mul 2)
  norm_num at hv
  refine hv.congr fun n => ?_
  have hm' := (integrable_kernel z).mono' (hm n) (hb n)
  have he (y : E) : |kernel (x n) y - kernel z y| =
      kernel (x n) y + kernel z y - 2 * d n y := by
    unfold d
    rcases le_total (kernel (x n) y) (kernel z y) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  simp only [shiftDistance, he]
  have hi' : Integrable (fun y => kernel (x n) y + kernel z y) (stdGaussian E) :=
    (integrable_kernel _).add (integrable_kernel _)
  rw [integral_sub hi' (hm'.const_mul _),
    integral_add (integrable_kernel _) (integrable_kernel _), integral_const_mul,
    integral_kernel, integral_kernel]
  ring

theorem shifted_integrable (x : E) {f : E → ℝ} (hf : Measurable f)
    (hb : ∀ y, |f y| ≤ 1) :
    Integrable (fun y => kernel x y * f y) (stdGaussian E) := by
  apply (integrable_kernel x).mono' ((continuous_kernel x).measurable.mul hf).aestronglyMeasurable
  refine ae_of_all _ fun y => ?_
  rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (kernel_pos _ _)]
  exact mul_le_of_le_one_right (kernel_pos _ _).le (hb _)

theorem shifted_difference (x z : E) {f : E → ℝ} (hf : Measurable f)
    (hb : ∀ y, |f y| ≤ 1) :
    |(∫ y, kernel x y * f y ∂stdGaussian E) -
      ∫ y, kernel z y * f y ∂stdGaussian E| ≤ shiftDistance x z := by
  have hu := shifted_integrable x hf hb
  have hv := shifted_integrable z hf hb
  rw [← integral_sub hu hv]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (hu.sub hv).abs ((integrable_kernel _).sub (integrable_kernel _)).abs ?_)
  intro y
  simp only [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb y)

end UniqueCFT.Transfer
end
