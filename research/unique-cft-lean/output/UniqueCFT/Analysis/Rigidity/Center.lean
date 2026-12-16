module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The local potential used on the center of a discrete block map.
A perturbation of the step is paid quadratically. The exponent is
strictly less than one, to permit summation along a confined path. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Center (f : E → E) where
  H : E → ℝ
  p : ℝ
  a : ℝ
  b : ℝ
  L : ℝ
  half : 1 / 2 ≤ p
  lt_one : p < 1
  pos : 0 < a
  slope_pos : 0 < b
  cost_pos : 0 < L
  slope : ∀ᶠ x in 𝓝 (0:E), |H x| ^ p ≤ b*‖f x‖
  gain : ∀ᶠ z : E × E in 𝓝 (0,0),
    a*‖f z.1‖^2 - L*‖z.2-z.1-f z.1‖^2 ≤ H z.2-H z.1

end UniqueCFT.Rigidity
end
