module

public import UniqueCFT.Lattice.Strip.Entropy
public import UniqueCFT.Lattice.Partition.Plane
public import UniqueCFT.Entropy.Strip.Upper
public import UniqueCFT.Entropy.Strip.Lower.Gap

/-! Both finite-window comparisons use the same bound for separated
rectangles in the pinned Gibbs boxes. The geometry is fixed before
passing to the thermodynamic limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep QFTModel.Ising3D
variable {C d : ℝ}

theorem planeStripGap_upper (ν : CriticalState) (hC : 0 ≤ C) (hd : 0 < d)
    (h : PlaneRectangleDomination C d) {w m θ : ℝ} (hw : 0 < w) (hm : 8 ≤ m)
    (ht : 0 < θ) (ht' : 8*θ ≤ 1) (hu : d ≤ θ*w) :
    stripGap (planeEntropy ν) w ≤
      stripMI (planeEntropy ν) ((m+2*θ)*w) ((m^2+m+2*θ)*w) ((1-2*θ)*w) / (m^2*w) +
      50*C/(m*θ*w) :=
  (planeStripEntropy ν).gap_upper (planeBufferedExterior ν hC hd h)
    (planeSeparatedStrips ν hd h) (stripPartition_of_domination ν hC h) hC hw hm ht ht' hu

theorem planeStripGap_lower (ν : CriticalState) (hC : 0 ≤ C) (hd : 0 < d)
    (h : PlaneRectangleDomination C d) {w D W g : ℝ} (hD : 0 < D) (hw : 0 < w)
    (hW : 0 < W) (hg : 0 < g) (hu : d ≤ g) :
    (stripMI (planeEntropy ν) D W w - 2*C*(3+max D W/g))/(W+g) ≤ stripGap (planeEntropy ν) w :=
  (planeStripEntropy ν).stripGap_lower (regionEntropy_exteriorMonotone (planeLaw ν))
    (planeBufferedExterior ν hC hd h) hD hw hW hg hu

end UniqueCFT
end
