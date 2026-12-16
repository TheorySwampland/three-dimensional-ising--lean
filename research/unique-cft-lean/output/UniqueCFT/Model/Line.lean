module

public import UniqueCFT.Model.PlaneLocality
public import UniqueCFT.Conformal.Spectrum.CompletedKinematics
public import UniqueCFT.Conformal.Pressure.Line

/-! Straight strip recovery for the completed net in the physical
orientation of the plane, with no additional uniformity or regularity
assumption on the continuum strip rate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Pulse Entropy.PulseWord.Algebra Entropy.Planar
open Spectrum Metric
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

theorem completed_line {r : ℝ}
    (s : RailSchedule (completedGround hμ hR).net (vacuum R) r)
    (v : Vacuum (vacuum R)) (hr : 0 < r) :
    Short.Line s v (bandRate (vacuum R) (completedGround hμ hR).net (2*r)) := by
  let D := canonical (ν := ν) hμ
  apply Short.line (completedKinematics hμ hR) hμ D (Wick.orientedPlane hμ hR)
    (Wick.orientedPlane_vacuum hμ hR) _ s v hr
  intro z t _
  rw [completed_disk hμ hR (plane_locality hμ hR), physicalPlane_eq hμ hR D,
    Function.comp_apply, D.openNet_eq isOpen_ball]

end UniqueCFT.GNS
end
