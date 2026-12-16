module

public import UniqueCFT.Conformal.Sector.Transfer.Heights
public import UniqueCFT.Conformal.Cap.Probe

/-! Transfer to the physical diamond heights using the two endpoint
readings for every heated local probe on the reconstructed field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sector

open Geometry.Wedge Geometry.RayCut UniqueCFT.Modular.Sector
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum Diamond.Future

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {L ρ : ℝ}

theorem completed_heights (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (hρ : 0 < ρ) (hL : 0 ≤ L) (hr : 2*ρ ≤ L)
    (hp : Pulse.Propagates (completedGround hμ hR).net)
    (hd : DiskLaw (completedGround hμ hR))
    (ht : ∀ u v : ℝ, 0 < u → 0 < v →
      (completedGround hμ hR).net.alg (tube u u v) =
        (completedGround hμ hR).net.cut (quad u⁻¹)) :
    CompletedHeights hμ hR hL ρ :=
  (Cap.endpoints hμ hR hρ hL hr).of_tube hr hp hd ht

end UniqueCFT.Entropy.Sector
end
