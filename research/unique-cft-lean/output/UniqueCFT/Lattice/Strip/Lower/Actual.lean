module

public import UniqueCFT.Lattice.Strip.Lower.Length
public import UniqueCFT.Lattice.PlaneRectangle

/-! The finite-depth strip limits for the critical plane state follow
from the actual lattice rectangle comparison. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep QFTModel.Ising3D Filter
open scoped Topology

variable (ν : CriticalState) {D w : ℝ}

/-- The critical plane information has a length limit at every positive
depth and every positive separation. -/
theorem tendsto_planeStripPairRate (hD : 0 < D) (hw : 0 < w) :
    Tendsto (fun L : ℝ => stripMI (planeEntropy ν) D L w / L) atTop
      (𝓝 (stripPairRate (planeEntropy ν) D w)) := by
  obtain ⟨_, _, hC, hd, h⟩ := exists_planeRectangleDomination ν
  exact planeStripPairRate_tendsto ν hC.le hd h hD hw

theorem tendsto_planeStripPairRate_depth (hw : 0 < w) :
    Tendsto (fun D : ℝ => stripPairRate (planeEntropy ν) D w) atTop
      (𝓝 (stripGap (planeEntropy ν) w)) := by
  obtain ⟨_, _, hC, hd, h⟩ := exists_planeRectangleDomination ν
  exact planeStripPairRate_depth ν hC.le hd h hw

/-- The inverse-depth error is uniform even for gaps smaller than
the microscopic threshold, provided the depth is large enough. -/
theorem exists_planeStripPairRate_error :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ D w : ℝ, d ≤ D → 0 < w →
      |stripGap (planeEntropy ν) w - stripPairRate (planeEntropy ν) D w| ≤ C / D := by
  obtain ⟨C, d, hC, hd, h⟩ := exists_planeRectangleDomination ν
  refine ⟨2*C, d, by positivity, hd, ?_⟩
  intro D w hD hw
  rw [mul_div_assoc]
  exact planeStripPairRate_error ν hC.le hd h hD hw

end UniqueCFT
end
