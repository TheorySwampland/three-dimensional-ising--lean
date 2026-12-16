module

public import UniqueCFT.Entropy.Loop.Turn.Range

/-! The part of the inclined arm swept between the two endpoints.
Both coordinates are measured outward from the upper right corner. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Turn

open Set

def shell (R δ : ℝ) := {z : ℂ | -z.re ∈ Ioo 0 (64*R) ∧
  -z.im ∈ Ioo (roof R 0 (-z.re)) (roof R δ (-z.re))}

end UniqueCFT.Entropy.Sweep.Shoulder.Turn
end
