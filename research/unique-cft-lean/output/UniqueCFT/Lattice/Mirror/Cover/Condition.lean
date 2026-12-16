module

public import UniqueCFT.Lattice.Mirror.Cover.Reading
import UniqueCFT.Lattice.Mirror.Cover.Cost

/-! The single-spin mirror channel with an absolute first moment of the
outer observable. This is uniform over all boundary patterns, even
when the pattern is very unlikely under the free measure. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack IsingI.BoxHit Filter Mixing

/-- One step across a coordinate mirror, tested against an arbitrary
real boundary observable. The constant is independent of the radius,
the boundary pattern, and the choice of axis. -/
theorem exists_single_boundary (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 0 < t → SingleBoundary ν C t := by
  obtain ⟨b, hb, hpred⟩ := exists_outer_prediction ν
  obtain ⟨D, hD, hread⟩ := Cover.exists_bounded_reading ν
  obtain ⟨A, hA, hscale⟩ := Cover.exists_step_cost ν b (by omega)
  obtain ⟨B, hB, hshort⟩ := Cover.exists_short_cost ν (2 * b)
  let C := max B (2 * D * A)
  refine ⟨C, hB.trans_le (le_max_left _ _), ?_⟩
  intro t ht
  apply Cover.singleBoundary_of_average
  intro i
  rcases lt_or_ge t (2 * b) with hsmall | hlarge
  · refine Eventually.of_forall fun N x _ H _ => ?_
    have hl : 2 ≤ C * Real.sqrt (density ν t) / (t : ℝ) :=
      (hshort t ht hsmall).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) (by positivity))
    exact (Cover.spinDifference_trivial i x H).trans
      (mul_le_mul_of_nonneg_right hl (average_abs_nonneg _ _ _))
  let r := t / b
  obtain ⟨hr₂, hbt, hrt, ht'⟩ := Cover.prediction_radius hb hlarge
  have hr : 0 < r := by unfold r; omega
  have hcost : 2 * (D * Real.sqrt (density ν r) / (r : ℝ)) ≤
      C * Real.sqrt (density ν t) / (t : ℝ) := by
    calc
      _ = 2 * D * (Real.sqrt (density ν r) / (r : ℝ)) := by ring
      _ ≤ 2 * D * (A * Real.sqrt (density ν t) / (t : ℝ)) :=
        mul_le_mul_of_nonneg_left (hscale _ _ hr hrt ht') (by positivity)
      _ = 2 * D * A * Real.sqrt (density ν t) / (t : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (Real.sqrt_nonneg _)) (by positivity)
  filter_upwards [hread r hr₂ i] with N hN
  intro x hx H hh
  obtain ⟨G, hl, hg, he⟩ := hpred (box N) 0 r t hr hbt H (Cover.local_outside hh)
  have hG := hN x hx G hg (Cover.on_shell hl)
  have hm := average_abs_nonneg (coupling (graph (box N))) 0 H
  rw [he _ (Cover.spinDifference_local hr hx), abs_mul,
    abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hm)]
  refine (mul_le_mul_of_nonneg_left hG (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hm)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hcost hm

end UniqueCFT.Mirror
end
