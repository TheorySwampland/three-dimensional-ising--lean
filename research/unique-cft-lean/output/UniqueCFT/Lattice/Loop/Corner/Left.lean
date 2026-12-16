module

public import UniqueCFT.Entropy.Loop.Corner.Depth
public import UniqueCFT.Lattice.Loop.Corner.PivotLimit

/-! The pivot estimate identifies the one-sided increment of the
actual plane entropy at almost every shoulder angle and height. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open QFTModel.Ising3D Set MeasureTheory Real TwoSided Inner.Polygon

variable {s M : ℝ}

theorem left_eq (ν : CriticalState) (h : StripEntropy (planeEntropy ν) M)
    (he : ExteriorDecay (planeEntropy ν)) (hs : 0 ≤ s) :
    ∀ᵐ β ∂volume.restrict (Ioo 0 (π/2)), ∀ᵐ y ∂volume.restrict (Ioi 0),
      rootCost (planeEntropy ν) (left s β) (-point s β y) =
        pressure (planeEntropy ν) (left s β) (-point s β y) := by
  filter_upwards [Pivot.graph_eq ν h he hs,ae_restrict_mem measurableSet_Ioo] with β hp hb
  exact left_eq_of_graph_eq hs hb hp

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
