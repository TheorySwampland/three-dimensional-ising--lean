module

public import UniqueCFT.Entropy.Strip.Lower.Length
public import UniqueCFT.Lattice.Strip.Entropy
public import UniqueCFT.Entropy.SweepExterior

/-! Length and depth limits at fixed lattice spacing for the critical
plane state, conditional only on the finite-rectangle domination. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep QFTModel.Ising3D Filter
open scoped Topology

variable (ν : CriticalState) {C d D w : ℝ}

theorem planeStripPairRate_tendsto (hC : 0 ≤ C) (hd : 0 < d)
    (h : PlaneRectangleDomination C d) (hD : 0 < D) (hw : 0 < w) :
    Tendsto (fun L : ℝ => stripMI (planeEntropy ν) D L w / L) atTop
      (𝓝 (stripPairRate (planeEntropy ν) D w)) :=
  (planeStripEntropy ν).tendsto_stripPairRate (regionEntropy_exteriorMonotone (planeLaw ν))
    (planeBufferedExterior ν hC hd h) hD hw.le

theorem planeStripPairRate_depth (hC : 0 ≤ C) (hd : 0 < d)
    (h : PlaneRectangleDomination C d) (hw : 0 < w) :
    Tendsto (fun D : ℝ => stripPairRate (planeEntropy ν) D w) atTop
      (𝓝 (stripGap (planeEntropy ν) w)) :=
  (planeStripEntropy ν).tendsto_pair_depth (regionEntropy_exteriorMonotone (planeLaw ν))
    (planeBufferedExterior ν hC hd h) hw

theorem planeStripPairRate_error (hC : 0 ≤ C) (hd : 0 < d)
    (h : PlaneRectangleDomination C d) (hk : d ≤ D) (hw : 0 < w) :
    |stripGap (planeEntropy ν) w - stripPairRate (planeEntropy ν) D w| ≤ 2 * (C / D) :=
  (planeStripEntropy ν).pair_error (regionEntropy_exteriorMonotone (planeLaw ν))
    (planeBufferedExterior ν hC hd h) (planeSeparatedStrips ν hd h) (hd.trans_le hk) hk hw

end UniqueCFT
end
