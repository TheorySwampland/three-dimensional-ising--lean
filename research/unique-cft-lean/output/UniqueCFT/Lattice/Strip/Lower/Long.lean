module

public import UniqueCFT.Entropy.Pulse.Short.LongStrip
public import UniqueCFT.Lattice.Strip.Lower.Canonical

/-! A single fixed depth works for all sufficiently long windows in
the actual critical plane law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Filter Sweep QFTModel.Ising3D

theorem longStrip_of_fixed (ν : CriticalState)
    {J : ℝ → ℝ → ℝ → ℝ} {N : ℕ → ℝ} {w : ℝ}
    (hN : Tendsto N atTop atTop) (hw : 0 < w)
    (hu : FixedRectangles (planeEntropy ν) J N) :
    LongStrip J w (canonicalRate J w) := by
  obtain ⟨C,d,hC,hd,h⟩ := exists_planeRectangleDomination ν
  exact longStrip_of_canonical (planeStripEntropy ν) (planeBufferedExterior ν hC.le hd h)
    (planeSeparatedStrips ν hd h) (stripPartition_of_domination ν hC.le h)
    (regionEntropy_exteriorMonotone (planeLaw ν)) hC.le hN hw hu

end UniqueCFT.Entropy.Pulse.Short
end
