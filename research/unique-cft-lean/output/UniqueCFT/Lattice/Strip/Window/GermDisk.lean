module

public import UniqueCFT.Lattice.Strip.Window.GermExterior
public import UniqueCFT.Lattice.Strip.Window.GermVolume

/-! Full plane prediction from the finite spin observations on disks
whose radius is the index of the realization. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Transfer

open Metric Entropy.Kosaki QFTModel.Ising3D Narrow.Germ
open StripWindow.Germ

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

theorem Realization.disk_limit (r : Realization ν p a μ) :
    GermLimit (bulkMap μ) (germSpace μ Set.univ) (fun n => spinSpace (r.measure n)
      (planeRecord (isBounded_closedBall (x := (0 : ℂ)) (r := (n : ℝ))) (r.limit.1.1 n))) := by
  intro u x h
  simpa only [lifted_disks] using (disks_exhaust r.limit.1).full r (u := u) (x := x) h

end UniqueCFT.Transfer
end
