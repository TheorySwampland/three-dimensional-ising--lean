module

public import UniqueCFT.Entropy.Loop.Turn.Gain
public import UniqueCFT.Lattice.Loop.TorquePanel
public import UniqueCFT.Lattice.Loop.Choose
public import UniqueCFT.Lattice.Half.Bound
public import UniqueCFT.Lattice.Mutual.Exterior
import Mathlib.Tactic.NormNum

/-! The physical lattice information budget bounds both branches
of the force by reversing the shoulders when the right one is larger. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open Entropy Entropy.Sweep Entropy.Sweep.Shoulder Entropy.Sweep.Shoulder.Turn
open QFTModel.Ising3D Real Set

theorem plane_forceGrowth (ν : CriticalState) (hg : Balance (planeEntropy ν) (1/2)) :
    ∃ C, ForceControl (planeForce ν) (1/16) C := by
  obtain ⟨δ,hδ,h⟩ := exists_range
  obtain ⟨K,hK,hh⟩ := planeHalfBound ν
  obtain ⟨D,hD,hd⟩ := planePanelBudget ν
    (show 1 ≤ Panel.Chart.aperture 2 by norm_num [Panel.Chart.aperture])
  have hs := planeStripEntropy ν
  have he := planeExteriorDecay ν
  have hb := balance_restrict hg (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  refine ⟨priceConstant K D δ,hb.control hs.submod hs.site (priceConstant_nonneg hK hD hδ) ?_⟩
  intro R u hR hu
  rcases le_total u R with hur|hru
  · exact one_force_bound (h R hR) hs he hg hh hK hd hD hu hur
  rw [hg.symmetric hR hu (by norm_num : (1/16:ℝ) ∈ Ioc 0 (1/2)),
    add_comm R u,add_right_comm (2:ℝ) R u]
  exact one_force_bound (h u hu) hs he hg hh hK hd hD hR hru

end UniqueCFT.Selection.Loop
end
