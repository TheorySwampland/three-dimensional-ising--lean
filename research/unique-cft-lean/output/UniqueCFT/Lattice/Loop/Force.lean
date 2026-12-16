module

public import UniqueCFT.Lattice.Half.Bound
public import UniqueCFT.Entropy.Loop.ForceTable

/-! Horizontal force control on the critical Ising plane, conditional
on finite-window identities, their limiting coefficients and the
large-height averaged comparison. The half-disk bound is a theorem
of the lattice model. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep QFTModel.Ising3D

/-- Genuine horizontal force read from the critical lattice. -/
abbrev planeForce (ν : CriticalState) := Shoulder.force (planeEntropy ν)

theorem planeForceControl (ν : CriticalState) {θ : ℕ → ℝ} {η τ : ℝ}
    (ht : Step.Torque (planeEntropy ν) θ τ) (hl : Step.LargeHeights (planeEntropy ν) τ)
    (ha : Shoulder.Translation (planeEntropy ν) η)
    (hc : Shoulder.ContactTorque (planeEntropy ν) η) :
    ∃ C, ForceControl (planeForce ν) η C := by
  obtain ⟨K,hK,hq⟩ := planeHalfBound ν
  exact hl.control ht (planeEntropy_submodular ν) (planeEntropy_siteBound ν) hK hq ha hc

theorem planeShoulderBalance (ν : CriticalState) {θ : ℕ → ℝ} {η τ : ℝ}
    (ht : Step.Torque (planeEntropy ν) θ τ)
    (ha : Shoulder.Translation (planeEntropy ν) η)
    (hc : Shoulder.ContactTorque (planeEntropy ν) η) :
    Shoulder.Balance (planeEntropy ν) η :=
  hc.balance ha ht (planeEntropy_submodular ν) (planeEntropy_siteBound ν)

end UniqueCFT
end
