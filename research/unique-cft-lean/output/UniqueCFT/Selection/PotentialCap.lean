module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Angular remainder weight used by the cap and transport estimates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

/-- Small-angle remainder weight h at aperture ε. -/
def capWeight (p ε θ : ℝ) := min ((θ / ε) ^ p) (ε / θ)

theorem capWeight.nonneg (p : ℝ) {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) :
    0 ≤ capWeight p ε θ :=
  le_min (Real.rpow_nonneg (div_pos hθ hε).le _) (div_pos hε hθ).le

end UniqueCFT.Selection
end
