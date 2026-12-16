module

public import UniqueCFT.Model.PlaneLocality
public import UniqueCFT.Entropy.Isolated.Represent

/-! An isolated-cut estimate for the sampled magnetic record holds with
the same constants on the physical plane and on its reconstructed
spacetime net. The coordinate exchange is a vacuum-preserving unitary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Set Entropy Entropy.Planar Entropy.Pulse PulseWord.Algebra
open Geometry.Pulse
open Coupling (globalGerm)
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {g : ℝ → ℝ} {r : ℝ}

namespace GNS

open Spectrum Entropy.Isolated

variable {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (D : Records μ)

theorem physical_isolated (h : BoundAt (Planar.vacuum globalGerm μ.toMeasure) D.net g r) :
    BoundAt (GNS.vacuum R) (physicalPlane hμ hR) g r := by
  apply h.transport (Wick.orientedPlane hμ hR) (norm_vacuum _ _)
    (Wick.orientedPlane_vacuum hμ hR)
  intro U hU
  rw [physicalPlane_eq hμ hR D, Function.comp_apply, D.openNet_eq hU]

theorem reconstructed_isolated (h : BoundAt (Planar.vacuum globalGerm μ.toMeasure) D.net g r) :
    BoundAt (GNS.vacuum R) (planeNet (completedGround hμ hR).net) g r := by
  rw [reconstructed_plane]
  exact physical_isolated hμ hR D h

theorem reconstructed_isolated_ae
    (h : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      BoundAt (Planar.vacuum globalGerm μ.toMeasure) D.net g t) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      BoundAt (GNS.vacuum R) (planeNet (completedGround hμ hR).net) g t :=
  h.mono fun _ ht => reconstructed_isolated hμ hR D ht

theorem reconstructed_isolatedCost
    (h : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      BoundAt (Planar.vacuum globalGerm μ.toMeasure) D.net g t) :
    IsolatedCost (GNS.vacuum R) (planeNet (completedGround hμ hR).net) :=
  isolatedCost_of_ae (reconstructed_isolated_ae hμ hR D h)

end GNS
end UniqueCFT
end
