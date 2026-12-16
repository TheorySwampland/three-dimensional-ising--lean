module

public import UniqueCFT.Lattice.Pinned.Disk
public import UniqueCFT.Lattice.Strip.Critical
public import UniqueCFT.Entropy.Loop.Disk
public import UniqueCFT.Selection.Loop.Straight

/-! Logarithmic estimates for the critical Ising plane. The constants
come from the lattice strip and disk estimates, without choosing a
subsequential field limit or assuming scale invariance. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Selection.Loop QFTModel.Ising3D Real

variable (ν : CriticalState)

/-- The signal X uses the strip gap at twice the radius, so the bound
from the strip is divided by two. -/
theorem planePairLog_bounds :
    ∃ K : ℝ, 0 < K ∧ ∀ t, 0 ≤ pairLog (planeEntropy ν) t ∧ pairLog (planeEntropy ν) t ≤ K := by
  obtain ⟨B, hb, h⟩ := planeStripGap_uniform ν
  refine ⟨B / 2, half_pos hb, fun t => ?_⟩
  have hp := mul_pos two_pos (exp_pos t)
  refine ⟨mul_nonneg (exp_pos t).le (planeStripGap_nonneg ν hp), ?_⟩
  unfold pairLog
  linarith only [h (2 * exp t) hp]

/-- Uniform upper bound on the perimeter-subtracted disk, at all times. -/
theorem planeDiskLog_upper : ∃ U, ∀ t, diskLog (planeEntropy ν) t ≤ U := by
  obtain ⟨C, d, _, _, h⟩ := planeDiskExterior ν
  exact ⟨diskUpper (log 2) C d, h.disk_upper (planeStripEntropy ν)
    (regionEntropy_exteriorMonotone (planeLaw ν)) (planeStripRate_bounded ν)⟩

theorem planeLogEstimate :
    ∃ K U, LogEstimate (planeEntropy ν) (log 2) K U := by
  obtain ⟨K, hk, hp⟩ := planePairLog_bounds ν
  obtain ⟨U, hu⟩ := planeDiskLog_upper ν
  exact ⟨K, U, planeStripEntropy ν, hk.le, fun t => (hp t).2, hu⟩

/-- The raw straight signal has a bounded negative-time integral and
an affine cumulative bound for positive time. -/
theorem planeStraightPrefix :
    ∃ A D, LinearIntegral (straightLog (planeEntropy ν)) A D := by
  obtain ⟨K, U, h⟩ := planeLogEstimate ν
  exact ⟨_, _, straight_prefix h⟩

/-- The smoothed signal is well-defined everywhere. Its integrated
bound has the same slope as the unsmoothed one. -/
theorem planeStraightSmooth {α : ℝ} (hα : 0 < α) :
    (∀ t, Weighted α (straightLog (planeEntropy ν)) t) ∧
    ∃ A D : ℝ, 0 ≤ D ∧ ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (smooth α (straightLog (planeEntropy ν))) MeasureTheory.volume 0 T ∧
      (∫ t in (0 : ℝ)..T, smooth α (straightLog (planeEntropy ν)) t) ≤ A + D * T := by
  obtain ⟨A, D, h⟩ := planeStraightPrefix ν
  exact ⟨h.weighted hα, _, D, h.slope, fun _ ht => ⟨h.interval hα ht, h.cumulative hα ht⟩⟩

end UniqueCFT
end
