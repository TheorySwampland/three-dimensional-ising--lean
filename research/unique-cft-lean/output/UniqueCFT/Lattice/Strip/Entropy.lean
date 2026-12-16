module

public import UniqueCFT.Lattice.Pinned.Strip

/-! The plane entropy of the critical state satisfies all algebraic strip
laws. The only input for the following width-uniform estimates is a
product domination on finite-volume rectangles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep QFTModel.Ising3D Filter Set
open scoped Topology

variable (ν : CriticalState) {C d : ℝ}

theorem planeStripEntropy : StripEntropy (planeEntropy ν) (Real.log 2) where
  submod := planeEntropy_submodular ν
  translate := planeEntropy_translation ν
  nonneg := planeEntropy_nonneg ν
  site := planeEntropy_siteBound ν
  empty := planeEntropy_empty ν
  triangle := by
    intro A B hAB
    have h := regionEntropy_abs_sub (planeLaw ν) (s := B \ A) (t := A) (u := B)
      disjoint_sdiff_self_left (Finset.sdiff_union_of_subset hAB)
    change regionEntropy (planeLaw ν) (B \ A) ≤ regionEntropy (planeLaw ν) A +
      regionEntropy (planeLaw ν) B
    linarith [(abs_le.mp h).1]

theorem planeStripRate_concave :
    ConcaveOn ℝ (Ioi 0) (stripRate (planeEntropy ν)) :=
  stripRate_concave (planeEntropy_submodular ν) (planeEntropy_translation ν)
    (planeEntropy_nonneg ν) (planeEntropy_siteBound ν)

theorem planeStripRate_monotone : MonotoneOn (stripRate (planeEntropy ν)) (Ioi 0) :=
  (planeStripEntropy ν).monotone

theorem planeStripRate_tendsto (hC : 0 ≤ C) (hd : 0 < d) (h : PlaneRectangleDomination C d) :
    Tendsto (stripRate (planeEntropy ν)) atTop (𝓝 (stripCeiling (planeEntropy ν))) :=
  tendsto_stripCeiling (planeStripRate_monotone ν)
    ((planeStripEntropy ν).bddAbove (planeBufferedExterior ν hC hd h))

theorem planeStripGap_bounds (hC : 0 ≤ C) (hd : 0 < d) (h : PlaneRectangleDomination C d)
    {w : ℝ} (hw : d ≤ w) :
    0 ≤ stripGap (planeEntropy ν) w ∧ stripGap (planeEntropy ν) w ≤ C / w := by
  have he := planeBufferedExterior ν hC hd h
  exact ⟨stripGap_nonneg ((planeStripEntropy ν).bddAbove he) (hd.trans_le hw),
    (planeStripEntropy ν).gap_le he (planeSeparatedStrips ν hd h) (hd.trans_le hw) hw⟩

end UniqueCFT
end
