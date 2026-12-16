module

public import UniqueCFT.Model.PlaneLocality
public import UniqueCFT.Model.WindowTrial
public import UniqueCFT.Conformal.Spectrum.CompletedKinematics
public import UniqueCFT.Conformal.Pressure.Budget.Swap
public import UniqueCFT.Conformal.Modular.Table.Tile.Cone

/-!
# The ray cut on a balanced magnetic tangent

All physical trial inequalities are realized on the original sequence,
on the same Hilbert space and at the same radii. The moving cap estimates
enter only through the two pulse families.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory Set Real
open Entropy Entropy.Sweep Entropy.Pulse Entropy.PulseWord.Algebra
open Geometry.Wedge Geometry.RayCut GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {α : ℝ} {μ : FieldLaw}
    {t : ℕ → ℝ} {y x : ℝ} {R : WightmanFamily 2}

namespace GNS

variable {a : ℕ → ℝ} (hm : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

theorem completed_local : PlanarLocal (planeNet (completedGround hm hR).net) := by
  rw [reconstructed_plane hm hR]
  exact physicalPlane_local hm hR

theorem completed_rigid : PlanarRigid (vacuum R) (planeNet (completedGround hm hR).net) := by
  rw [reconstructed_plane hm hR]
  exact physicalPlane_rigid hm hR

theorem completed_cover (r : ℝ) : CircleCover (planeNet (completedGround hm hR).net) r := by
  rw [reconstructed_plane hm hR]
  exact physicalPlane_cover hm hR r

def completed_reflection : Pulse.Reflection (completedGround hm hR).net (vacuum R) :=
  Pressure.Budget.reflection (completedKinematics hm hR)

end GNS

namespace BalancedTangent

variable (h : BalancedTangent ν p α t μ y x) (hα : 0 < α) (hR : IsWightmanReconstruction μ R)

include hα

theorem completed_saturation
    (hu : HasRows (GNS.vacuum R) (completedGround h.field hR).net) :
    y = x ∧ NetSaturation (GNS.vacuum R) (planeNet (completedGround h.field hR).net)
      (bandRate (GNS.vacuum R) (completedGround h.field hR).net) := by
  obtain ⟨hs,hw⟩ := h.physical_window_trials hR
  rw [← GNS.reconstructed_plane h.field hR] at hs hw
  exact h.physical_saturation hα strictMono_id (completedGround h.field hR).locality
    (GNS.completed_reflection h.field hR) (GNS.completed_local h.field hR)
    (fun r _ => GNS.completed_cover h.field hR r) (GNS.completed_rigid h.field hR) hs hw hu

theorem completed_terminal
    (hu : HasRows (GNS.vacuum R) (completedGround h.field hR).net) :
    let N := (completedGround h.field hR).net
    let Ω := GNS.vacuum R
    y = x ∧ ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), ∀ (L : ℝ)
      (q : Row N Ω (netContact Ω (planeNet N) r) r L (bandRate Ω N (2*r))), q.Tests →
      Tendsto (fun n => Schedule.terminal N Ω r L (q.τ n) (q.k n)) atTop (𝓝 0) := by
  obtain ⟨he,hs⟩ := h.completed_saturation hα hR hu
  exact ⟨he,hs.terminal_zero (GNS.vacuum_information R).unit
    (completedGround h.field hR).locality (GNS.completed_reflection h.field hR)⟩

theorem ray_cut (D : CutData (completedKinematics h.field hR).system)
    (hu : HasRows (GNS.vacuum R) (completedGround h.field hR).net)
    (ht : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      Modular.Table.Tile.Rows (completedGround h.field hR) (GNS.vacuum_information R) r
        (bandRate (GNS.vacuum R) (completedGround h.field hR).net (2*r)))
    {u w : ℝ} (ha : 0 < u) (hb : 0 < w) :
    (completedGround h.field hR).net.alg (tube u u w) =
      (completedGround h.field hR).net.cut (quad u⁻¹) := by
  have hs := (h.completed_saturation hα hR hu).2
  refine Modular.Table.Tile.cone (completedKinematics h.field hR) D
    (GNS.vacuum_information R) (GNS.completed_local h.field hR) ?_ ha hb
  rw [NetSaturation, ae_restrict_iff' measurableSet_Ioi] at hs
  rw [ae_restrict_iff' measurableSet_Ioi] at ht
  filter_upwards [hs,ht] with r hr hrt
  intro hr'
  exact ⟨_, _, (hr hr').2.1, (hr hr').2.2.1, hrt hr'⟩

end BalancedTangent

end UniqueCFT
end
