module

public import UniqueCFT.Model.AngularLimit
public import UniqueCFT.Lattice.Inner.Far.Result
public import UniqueCFT.Lattice.Loop.ForcePhysical
import Mathlib.Tactic.NormNum

/-! The two labels, polygon scale, speed, positive opening,
bank of arms and calibrated comparison on the given lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Selection Selection.Loop QFTModel.Ising3D

theorem plane_angular_parameter (ν : CriticalState) :
    ∃ P : AngularProfile, Nonempty (AngularParameter ν P) := by
  obtain ⟨K,A,hK,hA,h⟩ := exists_farArmBound ν (by norm_num : (0:ℝ) < 1/8) le_rfl
  obtain ⟨F,hf,hg,hv⟩ := plane_filletData ν
  exact exists_angular_parameter (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hK hA h hf hg (by norm_num) hv

end UniqueCFT
end
