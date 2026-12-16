module

public import UniqueCFT.Lattice.Mutual.Exterior
public import UniqueCFT.Entropy.Loop.ForceFinite

/-! The two-sided pressure on the critical Ising plane agrees with the
ordinary rooted pressure of every bounded Borel set. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep QFTModel.Ising3D

variable (ν : CriticalState) {B : Set ℂ}

theorem planeTwoSidedScore (hB : Window B) (a : Circle) (z : ℂ) :
    TwoSided.score (planeEntropy ν) (TwoSided.condition B z a) =
      Repair.score (planeEntropy ν) B a z :=
  TwoSided.finite_score (planeEntropy_submodular ν) (planeEntropy_siteBound ν)
    (planeExteriorDecay ν) hB a z

theorem planeTwoSidedPressure (hB : Window B) (z : ℂ) :
    TwoSided.pressure (planeEntropy ν) B z = Repair.pressure (planeEntropy ν) B z :=
  TwoSided.finite_pressure (planeEntropy_submodular ν) (planeEntropy_siteBound ν)
    (planeExteriorDecay ν) hB z

theorem planeTwoSidedExterior (hB : Window B) (z : ℂ) :
    TwoSided.pressure (planeEntropy ν) Bᶜ z = -Repair.pressure (planeEntropy ν) B z := by
  rw [TwoSided.pressure_compl, planeTwoSidedPressure ν hB]

end UniqueCFT
end
