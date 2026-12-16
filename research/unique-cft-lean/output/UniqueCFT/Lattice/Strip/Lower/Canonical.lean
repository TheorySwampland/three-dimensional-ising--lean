module

public import UniqueCFT.Lattice.Strip.Critical
public import UniqueCFT.Entropy.Strip.Lower.Identification

/-! At the critical lattice law the moving-width transfer and square
exhaustion require only fixed, separated rectangle comparisons. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep QFTModel.Ising3D Filter
open scoped Topology

variable {J : ℝ → ℝ → ℝ → ℝ} {N r : ℕ → ℝ} {w : ℝ}

/-- The critical lattice deficit yields a canonical window reading.
Neither a prior strip rate nor prior continuity is assumed. -/
theorem planeStrip_canonical (ν : CriticalState)
    (hN : Tendsto N atTop atTop) (hr : Tendsto r atTop (𝓝 w)) (hw : 0 < w)
    (hu : FixedRectangles (planeEntropy ν) J N) :
    Tendsto (fun n => N n * stripGap (planeEntropy ν) (N n*r n)) atTop
      (𝓝 (canonicalRate J w)) := by
  obtain ⟨C, d, hC, hd, h⟩ := exists_planeRectangleDomination ν
  exact (planeStripEntropy ν).tendsto_canonicalRate (planeBufferedExterior ν hC.le hd h)
    (planeSeparatedStrips ν hd h) (stripPartition_of_domination ν hC.le h)
    (regionEntropy_exteriorMonotone (planeLaw ν)) hC.le hN hr hw hu

/-- The finite continuum squares determine exactly the same reading. -/
theorem planeStrip_square (ν : CriticalState)
    (hN : Tendsto N atTop atTop) (hw : 0 < w)
    (hu : FixedRectangles (planeEntropy ν) J N) :
    Tendsto (fun L : ℝ => J L L w / L) atTop (𝓝 (canonicalRate J w)) := by
  obtain ⟨C, d, hC, hd, h⟩ := exists_planeRectangleDomination ν
  exact (planeStripEntropy ν).canonical_square (planeBufferedExterior ν hC.le hd h)
    (planeSeparatedStrips ν hd h) (stripPartition_of_domination ν hC.le h)
    (regionEntropy_exteriorMonotone (planeLaw ν)) hC.le hN hw hu

/-- The same conclusion holds along all subquadratic diagonal
exhaustions of moving rectangles, including the boosted windows. -/
theorem planeStrip_diagonal (ν : CriticalState) (hN : Tendsto N atTop atTop)
    (hw : 0 < w) (hu : FixedRectangles (planeEntropy ν) J N)
    {α : Type*} {l : Filter α} {D L : α → ℝ}
    (hD : Tendsto D l atTop) (hL : Tendsto L l atTop)
    (hs : Tendsto (fun x => D x / (L x)^2) l (𝓝 0)) :
    Tendsto (fun x => J (D x) (L x) w / L x) l (𝓝 (canonicalRate J w)) := by
  obtain ⟨C, d, hC, hd, h⟩ := exists_planeRectangleDomination ν
  exact (planeStripEntropy ν).canonical_diagonal (planeBufferedExterior ν hC.le hd h)
    (planeSeparatedStrips ν hd h) (stripPartition_of_domination ν hC.le h)
    (regionEntropy_exteriorMonotone (planeLaw ν)) hC.le hN hw hu hD hL hs

end UniqueCFT
end
