module

public import UniqueCFT.Entropy.Loop.Corner.Force
public import UniqueCFT.Entropy.Loop.Corner.AllForce
public import UniqueCFT.Lattice.Loop.Corner.Left
public import UniqueCFT.Lattice.Half.Bound
public import UniqueCFT.Lattice.Inner.Symmetry

/-! The horizontal pressure of every isolated rounded shoulder in the
actual critical plane. The one-sided strip calculation determines the
value, and the pivot estimate identifies the symmetric pressure. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Set MeasureTheory Real QFTModel.Ising3D Inner.Polygon TwoSided

variable (ν : CriticalState) {s β η : ℝ}

theorem plane_one_force (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) :
    IntegrableOn (fun y => rootCost (planeEntropy ν) (left s β) (-point s β y)) (Ioi 0) ∧
    (∫ y in Ioi (0:ℝ), rootCost (planeEntropy ν) (left s β) (-point s β y)) =
      stripCeiling (planeEntropy ν) / 2 * (1-cos β) := by
  obtain ⟨_,hK,hh⟩ := planeHalfBound ν
  exact one_force (planeStripEntropy ν) (planeEntropy_horizontalFlip ν)
    (planeExteriorDecay ν) hK hh hs hb

theorem plane_projected (hs : 0 < s) (hb : β ∈ Ioo 0 (π/2)) :
    IntegrableOn (fun y => pressure (planeEntropy ν) (left s β) (-point s β y)) (Ioi 0) ∧
    (∫ y in Ioi (0:ℝ), pressure (planeEntropy ν) (left s β) (-point s β y)) =
      stripCeiling (planeEntropy ν) / 2 * (1-cos β) :=
  all_force (planeStripEntropy ν) (planeEntropy_horizontalFlip ν) (planeExteriorDecay ν) hs
    (fun _ => plane_one_force ν hs.le)
    (left_eq ν (planeStripEntropy ν) (planeExteriorDecay ν) hs.le) hb

theorem plane_unitForce : Fillet.UnitForce (planeEntropy ν) (1/2) :=
  unitForce (planeStripEntropy ν) (planeEntropy_horizontalFlip ν) (planeExteriorDecay ν)
    (fun _ hs _ => plane_one_force ν hs.le)
    (fun _ hs => left_eq ν (planeStripEntropy ν) (planeExteriorDecay ν) hs.le)

theorem plane_unitForce_of_le (hη : η ≤ 1/2) :
    Fillet.UnitForce (planeEntropy ν) η :=
  fun s hs β hb => plane_unitForce ν s hs β ⟨hb.1,hb.2.trans hη⟩

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
