module

public import UniqueCFT.Model.OpeningTurn
public import UniqueCFT.Model.OpeningRate
public import UniqueCFT.Model.Wing
public import UniqueCFT.Conformal.Modular.Sector.Disk

/-! The physical disk identity on the completed net of one magnetic
tangent. A single family of shared rows supplies both the comparison
and the vanishing costs for the independently opened sectors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy.Sweep Entropy.Pulse Geometry.Pulse GNS.Spectrum
open UniqueCFT.Modular.Sector
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {t : ℕ → ℝ} {α y x : ℝ}

theorem GNS.completed_diskLaw (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (hs : TrialRows hμ hR)
    (hz : NetSaturation (vacuum R) (planeNet (completedGround hμ hR).net) (physicalStrip μ)) :
    DiskLaw (completedGround hμ hR) :=
  diskLaw_of_arms (vacuum_information R) (physical_propagation hμ hR)
    (completed_covariant hμ hR) (fun d => translation_vacuum R (Diamond.nullFrame.symm d))
    (completed_cover hμ hR) (completed_disk_tests hμ hR) (completed_openingTurn hμ hR)
    (fun r f _ hf i => arm_approximable hμ hR r f hf i) (completed_openingRate hμ hR hs hz)

theorem BalancedTangent.diskLaw (h : BalancedTangent ν p α t μ y x)
    (hR : IsWightmanReconstruction μ R) (hα : 0 < α) (ha : α < 1/2)
    (hs : GNS.TrialRows h.field hR) : DiskLaw (completedGround h.field hR) :=
  GNS.completed_diskLaw h.field hR hs (h.shared hR hα ha hs).2.1

end UniqueCFT
end
