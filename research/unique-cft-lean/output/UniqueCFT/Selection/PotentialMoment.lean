module

public import UniqueCFT.Selection.PotentialWeight
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith

/-! All polynomial moments of the exponential smoothing kernel are
finite. The shifted weight uses 1 + |t| so that it is submultiplicative
under addition. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Set Real
open scoped Pointwise

variable {α : ℝ}

/-- Finiteness of each absolute moment, by reduction to the positive
half-line gamma integral. -/
theorem timeKernel_moment (hα : 0 < α) (d : ℕ) :
    Integrable (fun x : ℝ => |x| ^ d * timeKernel α x) := by
  have hp := integrableOn_rpow_mul_exp_neg_mul_rpow
    (show (-1 : ℝ) < (d : ℝ) by linarith only [Nat.cast_nonneg (α := ℝ) d])
    (show (0 : ℝ) < 1 by norm_num) hα
  have hpos : IntegrableOn (fun x : ℝ => |x| ^ d * timeKernel α x) (Ioi 0) := by
    have hi := hp.const_mul (α / 2)
    refine IntegrableOn.congr_fun hi ?_ measurableSet_Ioi
    intro x hx
    simp only [timeKernel, abs_of_pos (mem_Ioi.mp hx), Real.rpow_natCast, Real.rpow_one]
    ring
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hpos⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def, abs_neg, timeKernel, neg_preimage, neg_Iio, neg_zero] using hpos

/-- The kernel with the standard polynomial growth weight. -/
def weightedKernel (α : ℝ) (d : ℕ) (x : ℝ) : ℝ := timeKernel α x * (1 + |x|) ^ d

theorem weightedKernel_integrable (hα : 0 < α) (d : ℕ) :
    Integrable (weightedKernel α d) := by
  have hk : Integrable (timeKernel α) := by simpa only [pow_zero, one_mul] using timeKernel_moment hα 0
  apply ((hk.add (timeKernel_moment hα d)).const_mul (2 ^ d)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold weightedKernel timeKernel
    fun_prop
  · refine Filter.Eventually.of_forall fun x => ?_
    have h₀ : 0 ≤ timeKernel α x := timeKernel_nonneg hα _
    have h1 : 0 ≤ 1 + |x| := by positivity
    have hle : (1 + |x|) ^ d ≤ 2 ^ d * (1 + |x| ^ d) := by
      rcases le_total |x| 1 with hl | hl
      · exact (pow_le_pow_left₀ h1 (show 1 + |x| ≤ 2 by linarith only [hl]) d).trans
          (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
      · have hu := pow_le_pow_left₀ h1 (show 1 + |x| ≤ 2 * |x| by linarith only [hl]) d
        rw [mul_pow] at hu
        exact hu.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
    rw [Real.norm_eq_abs, weightedKernel, abs_of_nonneg (mul_nonneg h₀ (pow_nonneg h1 _)),
      Pi.add_apply]
    exact (mul_le_mul_of_nonneg_left hle h₀).trans_eq (by ring)

/-- Translation does not change the moment of the centered kernel. -/
theorem weightedKernel_translate (hα : 0 < α) (d : ℕ) (t : ℝ) :
    Integrable (fun x => weightedKernel α d (x - t)) :=
  (measurePreserving_add_right (volume : Measure ℝ) (-t)).integrable_comp_of_integrable
    (weightedKernel_integrable hα d)

/-- Separate the polynomial cost at the center from that of the offset. -/
theorem polynomial_shift (d : ℕ) (x t : ℝ) :
    (1 + |x|) ^ d ≤ (1 + |x - t|) ^ d * (1 + |t|) ^ d := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  linarith only [abs_sub_abs_le_abs_sub x t, mul_nonneg (abs_nonneg (x - t)) (abs_nonneg t)]

end UniqueCFT.Selection
end
