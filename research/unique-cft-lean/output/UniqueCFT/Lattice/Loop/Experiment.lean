module

public import UniqueCFT.Lattice.Loop.Repair
public import UniqueCFT.Lattice.Loop.Force
public import UniqueCFT.Lattice.Inner.Symmetry
public import UniqueCFT.Lattice.Mutual.Exterior
public import UniqueCFT.Selection.Loop.Comparison
public import UniqueCFT.Entropy.Repair.Interior

/-! The measured angular experiment specialized to the critical
Ising lattice. The remaining force input is separated from the local
limits and from the comparison of original endpoint measurements. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Selection QFTModel.Ising3D Entropy Entropy.Sweep UniqueCFT.Geometry
open UniqueCFT.Geometry.FourArc

variable (ν : CriticalState) {P : AngularProfile} {N R r a β C : ℝ}

theorem planeLoopData (hp : P.U = loopProfile (planeEntropy ν) (planeForce ν))
    (hb : Shoulder.Balance (planeEntropy ν) P.η) (hf : ForceControl (planeForce ν) P.η C) :
    LoopData P (planeEntropy ν) (Real.log 2) :=
  ⟨planeStripEntropy ν, planeEntropy_horizontalFlip ν, hb, ⟨C,hf⟩, hp⟩

theorem planeLoopData_of_torque {θ : ℕ → ℝ} {τ : ℝ}
    (hp : P.U = loopProfile (planeEntropy ν) (planeForce ν))
    (ht : Step.Torque (planeEntropy ν) θ τ) (hl : Step.LargeHeights (planeEntropy ν) τ)
    (ha : Shoulder.Translation (planeEntropy ν) P.η)
    (hc : Shoulder.ContactTorque (planeEntropy ν) P.η) :
    LoopData P (planeEntropy ν) (Real.log 2) := by
  obtain ⟨_,hf⟩ := planeForceControl ν ht hl ha hc
  exact planeLoopData ν hp (planeShoulderBalance ν ht ha hc) hf

/-- Four physical arc interiors, read from their eight nearer ends. -/
theorem planeRepair_cost (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (ho : Ordered a)
    (hb : 0 ≤ β) (hw : β ≤ 2*a) :
    (planeRepair ν hn hR hr ho.toTiny β).cost =
      (R+r) * Repair.interior (Repair.field (planeStripEntropy ν).site
        (Repair.chart (mul_pos hn hR) (mul_pos hn hr) ho.toTiny) N) R r a β :=
  Repair.cost (planeStripEntropy ν).submod (planeStripEntropy ν).site (planeExteriorDecay ν)
    hn hR hr ho hb hw

end UniqueCFT
end
