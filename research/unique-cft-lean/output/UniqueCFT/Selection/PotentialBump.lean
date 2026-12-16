module

public import UniqueCFT.Selection.PotentialGreen
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Explicit nonempty class of smooth compact time tests, with arbitrary
room for simultaneous radius shifts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Set
open scoped ContDiff Interval

/-- The time test can be positive, even and supported inside an
arbitrarily short prescribed open interval about zero. -/
theorem TimeTest.exists_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : ℝ → ℝ, TimeTest φ ∧ ContDiff ℝ ∞ φ ∧ Function.Even φ ∧
      (∀ x, 0 ≤ φ x) ∧ tsupport φ ⊆ Ioo (-δ) δ := by
  let d := min δ 1
  have hd : 0 < d := lt_min hδ zero_lt_one
  let b : ContDiffBump (0 : ℝ) := ⟨d / 2 / 2, d / 2, half_pos (half_pos hd),
    half_lt_self (half_pos hd)⟩
  let φ := b.normed volume
  have hsmall (x : ℝ) (hx : x ∈ tsupport φ) : |x| < d := by
    rw [show tsupport φ = Metric.closedBall 0 b.rOut from b.tsupport_normed_eq,
      Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
    exact hx.trans_lt (half_lt_self hd)
  have hz (x : ℝ) (hx : 1 ≤ |x|) : x ∉ tsupport φ :=
    fun h => (hsmall x h).not_ge ((min_le_right δ 1).trans hx)
  have hsmooth : ContDiff ℝ ∞ φ := b.contDiff_normed
  refine ⟨φ, ⟨hsmooth.of_le (by simp), ?_, ?_⟩, hsmooth, b.normed_neg, b.nonneg_normed, ?_⟩
  · intro x hx
    exact ⟨(notMem_tsupport_iff_eventuallyEq.mp (hz x hx)).eq_of_nhds,
      deriv_of_notMem_tsupport (hz x hx)⟩
  · rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact b.integral_normed
    · intro x hx
      have hn : x ∉ tsupport φ := fun h =>
        hx (Ioo_subset_Ioc_self (abs_lt.mp ((hsmall _ h).trans_le (min_le_right _ _))))
      exact (notMem_tsupport_iff_eventuallyEq.mp hn).eq_of_nhds
  · exact fun x hx => abs_lt.mp ((hsmall x hx).trans_le (min_le_left _ _))

end UniqueCFT.Selection
end
