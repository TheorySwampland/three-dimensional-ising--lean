module

public import UniqueCFT.Entropy.Inner.Far.Contact
public import UniqueCFT.Lattice.Inner.Rectangle.Limit

/-! The three windows in every arm reading are bounded at fixed
radius. They stabilize in each observation frame before taking the
infinite-volume limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column

open Filter QFTModel.Ising3D UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
open scoped Topology

theorem reading_limit (g : Column) (r : ℝ) (i j : Bool) (ν : CriticalState)
    (ω : Circle × ℂ) :
    Tendsto (fun n => g.reading r i j (planeBox n) (position ω) (profile n ∅)) atTop
      (𝓝 (g.sample r i j (planeEntropy ν) ω)) :=
  frame_limit ν (g.window_branch r i j true) (g.window_disk r i j)
    (g.window_branch r i j false) ω

end UniqueCFT.Entropy.Sweep.Inner.Far.Column
end
