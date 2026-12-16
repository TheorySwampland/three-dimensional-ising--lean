module

public import UniqueCFT.Model.Height
public import UniqueCFT.Model.DiskLaw
public import UniqueCFT.Model.BalancedRows
public import UniqueCFT.Model.MaskedSaturation

/-!
# From the physical pulse rows to dilation covariance

On one completed magnetic net the saturated row supplies both the
independently opened sectors and every ray cut. This applies equally
to an upper bound obtained with moving angular masks.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Set GNS.Spectrum Entropy Entropy.Pulse Entropy.Sweep
open Entropy.Sweep.Inner.Saturation Selection Geometry.Wedge
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {R : WightmanFamily 2} {t a : ℕ → ℝ} {α x y : ℝ}

namespace GNS

variable (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)

theorem heights_of_saturation (hc : IsolatedCost (vacuum R) (planeNet (completedGround hμ hR).net))
    (hs : TrialRows hμ hR)
    (hz : NetSaturation (vacuum R) (planeNet (completedGround hμ hR).net) (physicalStrip μ)) :
    Magnetic.WindowHeights hμ hR :=
  physical_window_heights hμ hR (completed_diskLaw hμ hR hs hz)
    (ray_of_saturation hμ hR (completed_cuts hμ hR hc) hs hz)

theorem fixed_of_net_budget (hα : 0 < α)
    (hb : NetBudget (vacuum R) (planeNet (completedGround hμ hR).net) α
      (stripAverage physicalStrip α μ))
    (hc : IsolatedCost (vacuum R) (planeNet (completedGround hμ hR).net))
    (hs : TrialRows hμ hR) :
    IsFixedTangent p μ ∧
      NetSaturation (vacuum R) (planeNet (completedGround hμ hR).net) (physicalStrip μ) := by
  have hz := saturation_of_budget hμ hR hα hb hs
  exact ⟨fixed_of_diamond_heights hμ hR (heights_of_saturation hμ hR hc hs hz),hz⟩

end GNS

namespace BalancedTangent

variable (h : BalancedTangent ν p α t μ y x) (hR : IsWightmanReconstruction μ R)
    (hα : 0 < α) (ha : α < 1/2)

include hα ha

theorem heights_of_stages (hs : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
    StageRows (completedKinematics h.field hR) (GNS.vacuum_information R) r) :
    Magnetic.WindowHeights h.field hR := by
  have hu := h.trial_rows_of_stages hR hα ha hs
  exact h.window_heights hR hα ha hu (GNS.completed_diskLaw h.field hR hu)

end BalancedTangent
end UniqueCFT
end
