module

public import UniqueCFT.Model.PhysicalPlane
public import UniqueCFT.Conformal.Spectrum.CompletedGround

/-! The horizontal section of the completed spacetime net. The remaining
input is relative locality of the actual plane readings and the original
magnetic operators. No scaling law is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Geometry.Wedge Geometry.Pulse Metric
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Spectrum UniqueCFT.Modular.Bisognano

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

def PlaneCommutation : Prop :=
  Completion.PlaneLocal (ground hμ hR).net (physicalPlane hμ hR)

variable (hp : PlaneCommutation hμ hR)

include hp

theorem physicalPlane_le {A : Set ℂ} {S : Set Point} (ha : plane '' A ⊆ S) :
    physicalPlane hμ hR A ≤ (completedGround hμ hR).net.alg S :=
  Completion.PlaneLocal.le hp (physicalPlane_generated hμ hR) ha

theorem completed_disk (z : ℂ) (r : ℝ) :
    (completedGround hμ hR).net.alg (develop (ball z r)) = physicalPlane hμ hR (ball z r) :=
  Completion.PlaneLocal.disk hp (physicalPlane_generated hμ hR)
    (completedGround hμ hR).locality (physicalPlane_dual hμ hR) z r

theorem completedPlane_eq :
    Entropy.Pulse.planeNet (completedGround hμ hR).net = physicalPlane hμ hR :=
  physicalPlane_eq_of_disks hμ hR (fun z r _ => completed_disk hμ hR hp z r)

end UniqueCFT.GNS
end
