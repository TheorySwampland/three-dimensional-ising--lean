module

public import UniqueCFT.Model.CompletedPlane
public import UniqueCFT.Conformal.Spectrum.Center

/-! Transfer between the plane locality statement and its representation
on any realization of the lattice limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy.Planar UniqueCFT.Modular.Bisognano Spectrum Metric
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

theorem planeCommutation_iff (D : Records μ) :
    PlaneCommutation hμ hR ↔ Completion.PlaneLocal (ground hμ hR).net
      (represent (Wick.orientedPlane hμ hR) ∘ D.openNet) := by
  rw [PlaneCommutation,physicalPlane_eq hμ hR D]

theorem center_disk (hp : PlaneCommutation hμ hR) (D : Records μ) (r : ℝ) :
    Diamond.Future.completed hμ hR (-r) (2*r) = Wick.planeReading hμ hR D (ball 0 r) :=
  Wick.center_disk hμ hR D ((planeCommutation_iff hμ hR D).mp hp) r

theorem completed_disk_reading (hp : PlaneCommutation hμ hR) (D : Records μ) (z : ℂ) (r : ℝ) :
    (completedGround hμ hR).net.alg (Geometry.Pulse.develop (ball z r)) =
      Wick.planeReading hμ hR D (ball (Wick.planeSwap z) r) := by
  rw [completed_disk hμ hR hp,physicalPlane,magneticPlane_eq hμ hR D,
    Function.comp_apply,show Wick.planeSwap ⁻¹' ball z r = ball (Wick.planeSwap z) r
      from Wick.swapPlane.preimage_ball z r,D.openNet_eq isOpen_ball]
  rfl

end UniqueCFT.GNS
end
