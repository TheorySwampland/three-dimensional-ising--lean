module

public import UniqueCFT.Lattice.Report.Softmax
import Mathlib.Tactic.Linarith

/-! The normalized quadrature error is a bounded continuous function
of the signal and tends to zero pointwise. This is enough to choose
one quadrature for an entire neighborhood of a fixed field law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Quadrature

open MeasureTheory Filter ProbabilityTheory Observation
open scoped Classical Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (q : SimpleFunc E E)

theorem cost_tendsto (x : E) :
    Tendsto (fun n => cost (rounded E n) x) atTop (𝓝 0) := by
  let L := fun n y => density (rounded E n) x (rounded E n y)
  have hi := Gaussian.integrable_kernel x
  have hj (n) : Integrable (L n) (stdGaussian E) :=
    integrable_sample _ _ (density _ _)
  let m := fun n y => min (Gaussian.kernel x y) (L n y)
  have hm (n) : Integrable (m n) (stdGaussian E) := hi.inf (hj n)
  have hb (n) : ∀ᵐ y ∂stdGaussian E, ‖m n y‖ ≤ Gaussian.kernel x y := by
    refine ae_of_all _ fun y => ?_
    rw [Real.norm_eq_abs, abs_of_pos (lt_min (Gaussian.kernel_pos _ _) (density_pos _ _ _))]
    exact min_le_left _ _
  have ht : ∀ᵐ y ∂stdGaussian E, Tendsto (fun n => m n y) atTop (𝓝 (Gaussian.kernel x y)) :=
    ae_of_all _ fun y => by
      simpa only [min_self] using!
        (tendsto_const_nhds (x := Gaussian.kernel x y)).min (density_tendsto x y)
  have h := tendsto_integral_of_dominated_convergence (Gaussian.kernel x)
    (fun n => (hm n).aestronglyMeasurable) hi hb ht
  rw [Gaussian.integral_kernel] at h
  have h' := (tendsto_const_nhds (x := (2 : ℝ))).sub (h.const_mul 2)
  norm_num at h'
  refine h'.congr fun n => ?_
  have he (y) : |Gaussian.kernel x y - L n y| =
      Gaussian.kernel x y + L n y - 2 * m n y := by
    unfold m
    rcases le_total (Gaussian.kernel x y) (L n y) with hh | hh
    · rw [min_eq_left hh, abs_of_nonpos (sub_nonpos.mpr hh)]
      ring
    rw [min_eq_right hh, abs_of_nonneg (sub_nonneg.mpr hh)]
    ring
  change _ = ∫ y, |Gaussian.kernel x y - L n y| ∂stdGaussian E
  simp_rw [he]
  have ha : Integrable (fun y => Gaussian.kernel x y + L n y) (stdGaussian E) := hi.add (hj n)
  rw [integral_sub ha ((hm n).const_mul _), integral_const_mul,
    integral_add hi (hj n), Gaussian.integral_kernel, show (∫ y, L n y ∂stdGaussian E) = 1 from
      integral_density _ _]
  norm_num

theorem cost_difference (x z : E) :
    |cost q x - cost q z| ≤ Transfer.shiftDistance x z +
      (weights (stdGaussian E) q).mean (fun y => |density q x y.val - density q z y.val|) := by
  have hi := Gaussian.integrable_kernel (E := E)
  have hj (w : E) := integrable_sample (stdGaussian E) q (density q w)
  rw [cost, cost, ← integral_sub (hi _ |>.sub' (hj x) |>.abs) (hi _ |>.sub' (hj z) |>.abs),
    ← formula _ _ (fun y => |density q x y - density q z y|), Transfer.shiftDistance,
    ← integral_add ((hi x).sub' (hi z)).abs ((hj x).sub' (hj z)).abs]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((((hi x).sub' (hj x)).abs.sub' ((hi z).sub' (hj z)).abs)).abs
    (((hi x).sub' (hi z)).abs.add ((hj x).sub' (hj z)).abs) ?_)
  intro y
  apply (abs_abs_sub_abs_le _ _).trans
  rw [sub_sub_sub_comm]
  exact abs_sub _ _

theorem continuous_cost : Continuous (cost q) := by
  apply continuous_iff_seqContinuous.mpr
  intro u x hu
  rw [tendsto_iff_dist_tendsto_zero]
  have ht : Continuous (fun z =>
      (weights (stdGaussian E) q).mean (fun y => |density q z y.val - density q x y.val|)) :=
    continuous_finsetSum _ fun y _ =>
      continuous_const.mul (((continuous_density q y.val).sub continuous_const).abs)
  have h := (Transfer.shiftDistance_tendsto hu).add ((ht.tendsto x).comp hu)
  simp only [Function.comp_apply, sub_self, abs_zero, Law.mean_const, add_zero] at h
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h
  rw [Function.comp_apply, Real.dist_eq]
  exact cost_difference q _ _

end UniqueCFT.Report.Quadrature
end
