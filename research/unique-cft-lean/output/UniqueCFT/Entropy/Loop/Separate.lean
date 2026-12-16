module

public import UniqueCFT.Entropy.Loop.Quarter
public import UniqueCFT.Entropy.Strip.Rate

/-! Uniform information bounds for both separated pairs of the loop.
Over the lattice separation threshold use the disk exterior estimate.
Below the threshold use the areas of two bounded disks. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Real Metric MeasureTheory

/-- The radius-to-gap ratio in the quarter-sweep comparison is 172. -/
def separatorBound (b C d : ℝ) : ℝ := max (173 * |C|) (2 * π * (173 * d) ^ 2 * b)

namespace DiskExterior

variable {S : Finset Site → ℝ} {b C d R r w : ℝ}

/-- A bound uniform in the common scale, including sub-lattice radii. -/
theorem comparable (hd : DiskExterior S C d) (h : StripEntropy S b)
    (hr : 0 < r) (hw : 0 < w) (hc : r ≤ 172 * w) :
    exteriorCost S (ball 0 r) (ball 0 (r + w)) ≤ separatorBound b C d := by
  unfold separatorBound
  rcases le_total d w with ha | ha
  · apply le_max_of_le_left
    apply (hd r w hr hw ha).trans
    rw [mul_comm (173 : ℝ)]
    exact mul_le_mul (le_abs_self C)
      (by linarith only [(div_le_iff₀ hw).mpr hc]) (by positivity) (abs_nonneg _)
  apply le_max_of_le_right
  have h₁ := average_le_area h.site h.empty (window_ball 0 r)
  have h₂ := average_le_area h.site h.empty (window_ball 0 (r + w))
  rw [area_ball _ hr.le] at h₁
  rw [area_ball _ (add_pos hr hw).le] at h₂
  have hb := (abs_nonneg _).trans (h.site 0 ∅)
  have hu := mul_nonneg pi_pos.le hb
  have hs := pow_le_pow_left₀ hr.le (show r ≤ 173 * d by linarith) 2
  have ht := pow_le_pow_left₀ (add_pos hr hw).le (show r + w ≤ 173 * d by linarith) 2
  unfold exteriorCost
  linarith only [h₁, h₂, average_nonneg h.nonneg
    (ball (0 : ℂ) (r + w) \ ball 0 r), mul_le_mul_of_nonneg_right hs hu,
    mul_le_mul_of_nonneg_right ht hu]

/-- The two mutual informations controlling J* cost only a constant,
independently of the lattice magnification. -/
theorem loop_bound (hd : DiskExterior S C d) (h : StripEntropy S b)
    (he : ExteriorMonotone S) (hR : 0 < R) (hr : 0 < r) (hl : r ≤ 2 * R) (hu : R ≤ 2 * r) :
    mutualCost S (loopQuarter R r 1) (loopQuarter R r (-1)) +
      exteriorCost S (ball 0 R) (ball 0 (R + 2 * r)) ≤ 2 * separatorBound b C d := by
  have hp := add_pos hR hr
  rw [two_mul (separatorBound b C d)]
  apply add_le_add
  · exact (LoopQuarter.mutual_le he h.translate hp hl).trans
      (hd.comparable h (by positivity) (by positivity) (by linarith))
  · exact hd.comparable h hR (mul_pos two_pos hr) (by linarith)

end DiskExterior
end UniqueCFT.Entropy.Sweep
end
