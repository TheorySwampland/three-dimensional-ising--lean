module

public import StressTensor.IsingIII.EvenCurrent.Geometry.Frame
import UniqueCFT.Analysis.HarmonicProfile
import UniqueCFT.Conformal.Deformation.Basic
import Mathlib.Tactic.Linarith

/-! A single neighborhood of the zero conformal parameter avoids all
poles on the ball used to test the current. -/

@[expose] public section
namespace StressTensor.IsingIII.EvenCurrent

open Filter QFTInfra.Foundation UniqueCFT UniqueCFT.Observation
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

theorem eventually_regular :
    ∀ᶠ b : Point 2 in 𝓝 0, ∀ x : Point 2, radius x < 1/4 → 0 < specialDenom b x := by
  filter_upwards [Metric.ball_mem_nhds (0 : Point 2) (show (0 : ℝ) < 1/4 by norm_num)]
    with b hb x hx
  rw [Metric.mem_ball, dist_zero_right] at hb
  exact Deformation.denom_pos ((norm_le_euclidean_radius x).trans hx.le) (by linarith)

end StressTensor.IsingIII.EvenCurrent
