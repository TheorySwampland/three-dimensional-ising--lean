module

public import UniqueCFT.Lattice.Loop.ForceGrowth
public import UniqueCFT.Lattice.Loop.ForcePrimitive
public import UniqueCFT.Lattice.Loop.Corner.Force
public import UniqueCFT.Lattice.Loop.RealBalance
import Mathlib.Tactic.NormNum

/-! At a fixed small opening the actual critical entropy supplies the
horizontal force bound, the two-way balance and the radius variation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open Entropy Entropy.Sweep Entropy.Sweep.Shoulder QFTModel.Ising3D

theorem plane_filletData (ν : CriticalState) :
    ∃ F, ForceControl (planeForce ν) (1/16) F ∧
      Balance (planeEntropy ν) (1/16) ∧ FilletVariation ν (1/16) := by
  have hg := planeForceBalance ν
  obtain ⟨F,hf⟩ := plane_forceGrowth ν hg
  have hη : (1/16:ℝ) ≤ 1/2 := by norm_num
  have hb := balance_restrict hg hf.positive hη
  exact ⟨F,hf,hb,plane_filletVariation (Corner.plane_unitForce_of_le ν hη) hb hf hη⟩

end UniqueCFT.Selection.Loop
end
