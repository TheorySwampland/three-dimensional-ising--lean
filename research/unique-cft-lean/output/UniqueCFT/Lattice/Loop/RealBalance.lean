module

public import UniqueCFT.Entropy.Loop.TorquePhysical
public import UniqueCFT.Entropy.Loop.Corner.Restore
public import UniqueCFT.Lattice.Loop.TorquePanel
public import UniqueCFT.Lattice.Strip.Entropy
public import UniqueCFT.Lattice.Half.Bound

/-! Horizontal force balance on the original critical plane. The
information estimate, the exterior limit, the rectangular strip law
and the single-site bounds hold on that same lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep QFTModel.Ising3D

theorem planeInnerBalance (ν : CriticalState) : Shoulder.InnerBalance (planeEntropy ν) := by
  obtain ⟨_,hk,hh⟩ := planeHalfBound ν
  exact Shoulder.inner_balance (planeStripEntropy ν) (planeExteriorDecay ν) hh hk
    (fun _ hk => planePanelBudget ν hk)

theorem planeForceBalance (ν : CriticalState) : Shoulder.Balance (planeEntropy ν) (1/2) :=
  (planeInnerBalance ν).balance (planeEntropy_siteBound ν)

end UniqueCFT
end
