module

public import UniqueCFT.Model.Shared
public import UniqueCFT.Model.Magnetic
public import UniqueCFT.Conformal.Sector.Transfer.Conclusion

/-!
# Heights on the reconstructed magnetic field

Use the same completed net for the physical arms, both ends of every
heated probe and the scaling action on the field. The disk law may
be deduced after proving saturation on this very net.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open GNS.Spectrum Modular.Sector Entropy Entropy.Sweep Entropy.Pulse
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Geometry.Wedge Geometry.RayCut

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {R : WightmanFamily 2} {t a : ℕ → ℝ} {α x y : ℝ}

theorem physical_window_heights (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)
    (hd : DiskLaw (completedGround hμ hR))
    (ht : ∀ u v : ℝ, 0 < u → 0 < v →
      (completedGround hμ hR).net.alg (tube u u v) =
        (completedGround hμ hR).net.cut (quad u⁻¹)) :
    Magnetic.WindowHeights hμ hR := by
  apply Magnetic.windowHeights_of_all
  intro ρ hρ
  exact Entropy.Sector.completed_heights hμ hR hρ (by positivity) le_rfl
    (GNS.physical_propagation hμ hR) hd ht

namespace BalancedTangent

variable (h : BalancedTangent ν p α t μ y x) (hR : IsWightmanReconstruction μ R)
    (hα : 0 < α) (ha : α < 1/2) (hs : GNS.TrialRows h.field hR)
    (hd : NetSaturation (GNS.vacuum R) (planeNet (completedGround h.field hR).net)
      (physicalStrip μ) → DiskLaw (completedGround h.field hR))

include hα ha hs hd

theorem window_heights : Magnetic.WindowHeights h.field hR := by
  obtain ⟨_,hz,ht⟩ := h.shared hR hα ha hs
  exact physical_window_heights h.field hR (hd hz) ht

theorem fixed_of_rows : IsFixedTangent p μ :=
  fixed_of_diamond_heights h.field hR (h.window_heights hR hα ha hs hd)

theorem conformal_of_rows :
    IsNonGaussianQuantumField μ R ∧ ∃ Δ : ℝ, IsConformalField μ Δ ∧ 1/2 < Δ ∧ Δ < 3/4 :=
  conformal_of_diamond_heights h.field hR (h.window_heights hR hα ha hs hd)

end BalancedTangent
end UniqueCFT
end
