module

public import UniqueCFT.Analysis.SecondDifferenceLine
public import UniqueCFT.Analysis.Harmonic

/-! The centered cubic lattice Laplacian converges at a point of C² regularity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter QFTInfra.Foundation
open scoped Topology ContDiff

variable {f : Point 2 → ℝ} {x : Point 2}

/-- The centered cubic Laplacian only needs two derivatives near x. -/
theorem tendsto_diffLaplacian_of_two (hf : ContDiffAt ℝ 2 f x) :
    Tendsto (fun h => diffLaplacian h f x) (𝓝[>] 0) (𝓝 (laplacian3 f x)) := by
  unfold diffLaplacian laplacian3
  exact tendsto_finsetSum _ fun i _ => tendsto_secondDifference hf (Pi.single i 1)

/-- Smooth functions give the same limit on a punctured domain. -/
theorem tendsto_diffLaplacian (hf : ContDiffAt ℝ ∞ f x) :
    Tendsto (fun h => diffLaplacian h f x) (𝓝[>] 0) (𝓝 (laplacian3 f x)) :=
  tendsto_diffLaplacian_of_two (hf.of_le (by simp))

end UniqueCFT
end
