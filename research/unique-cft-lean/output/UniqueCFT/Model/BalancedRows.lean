module

public import UniqueCFT.Model.RowPhysical

/-! At a balanced tangent both the short-word budget and straight
contact estimate follow from the lattice. Only the replacement
argument at each good radius remains. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.BalancedTangent

open Filter MeasureTheory Set Entropy Entropy.Pulse Entropy.Sweep
open Geometry.Wedge Geometry.Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {α : ℝ} {μ : FieldLaw}
    {t : ℕ → ℝ} {y x : ℝ} {R : WightmanFamily 2}
    (h : BalancedTangent ν p α t μ y x) (hR : IsWightmanReconstruction μ R)
    (hα : 0 < α) (ha : α < 1/2)

include hα ha

theorem row_budget :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
      ∃ g, ContactBound (GNS.vacuum R) (planeNet (completedGround h.field hR).net) r g ∧
      ∀ d : RailSchedule (completedGround h.field hR).net (GNS.vacuum R) r,
        ∃ φ, Pulse.Short.Budget d (GNS.vacuum_information R) φ := by
  have hw := (h.physical_window_trials hR).2
  rw [← GNS.reconstructed_plane h.field hR] at hw
  have hv := (GNS.vacuum_information R).unit
  have ht := h.arms_of_windows hα hv (GNS.completed_local h.field hR)
    (GNS.completed_rigid h.field hR) (fun r _ => GNS.completed_cover h.field hR r) hw
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ht,h.radii hα ha] with r hr hh hr'
  exact ⟨_,hh.2.1.bound_of_log ν hv h.late hr hr'.1 le_rfl,h.short_budget hR hα ha hr⟩

theorem trial_rows_of_stages
    (hs : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
      StageRows (completedKinematics h.field hR) (GNS.vacuum_information R) r) :
    GNS.TrialRows h.field hR :=
  GNS.trial_rows_of_stages h.field hR (h.isolated_cost hR hα ha)
    (fun r _ => h.comparison hR hα ha (2*r)) (h.row_budget hR hα ha) hs

end UniqueCFT.BalancedTangent
end
