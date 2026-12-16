module

public import UniqueCFT.Conformal.Sector.Transfer.Probe
public import UniqueCFT.Conformal.Sector.Laws

/-! Closing the bounded-profile hypothesis on the completed net.
The same disk comparison supplies the scalar four-corner equations
and fills the seams of a bounded angular partition. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sector

open Geometry.Sector Geometry.Wedge Geometry.RayCut
open UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Sector
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum Diamond.Future

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {L ρ : ℝ} {hL : 0 ≤ L}

theorem PhysicalEnds.of_disk (h : PhysicalEnds hμ hR hL ρ) (hρ : 2*ρ ≤ L)
    (hp : Pulse.Propagates (completedGround hμ hR).net)
    (hd : DiskLaw (completedGround hμ hR))
    (hr : Rays (completedGround hμ hR)) :
    CompletedHeights hμ hR hL ρ := by
  have hf : Removes (completedGround hμ hR) := removes hp hr
  have ha : AllCorners (completedGround hμ hR) := allCorners (completedKinematics hμ hR) hd
  exact h.completed hρ hd hf fun _ hc => (laws hμ hR ha hf hc).value

theorem PhysicalEnds.of_tube (h : PhysicalEnds hμ hR hL ρ) (hρ : 2*ρ ≤ L)
    (hp : Pulse.Propagates (completedGround hμ hR).net)
    (hd : DiskLaw (completedGround hμ hR))
    (ht : ∀ u v : ℝ, 0 < u → 0 < v →
      (completedGround hμ hR).net.alg (tube u u v) =
        (completedGround hμ hR).net.cut (quad u⁻¹)) :
    CompletedHeights hμ hR hL ρ :=
  h.of_disk hρ hp hd (rays_of_tube (completed_covariant hμ hR) ht)

end UniqueCFT.Entropy.Sector
end
