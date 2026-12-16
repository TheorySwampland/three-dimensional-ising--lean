module

public import UniqueCFT.Model.Shared
public import UniqueCFT.Conformal.Modular.Sector.OpeningRate

/-! The selected pulse trials provide complete physical arms at
every fixed positive length. Their limiting joint charge vanishes
at almost every radius where the disk slope is saturated. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory Set Geometry.Wedge Geometry.Pulse Entropy Entropy.Pulse
open Entropy.Sweep Entropy.PulseWord.Algebra Entropy.Planar Modular.Inclusion
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

namespace Entropy.Pulse.SharedRows

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {G : Ground H} {v : Vacuum G.vacuum} {R z : ℝ}

theorem openingRate (d : SharedRows G v R z) (hJ : Reflection G.net G.vacuum)
    (hd : ArmLaw (netContact G.vacuum (planeNet G.net) R) z)
    (hz : armSlope (netContact G.vacuum (planeNet G.net) R) = z)
    (ht : ∀ L : ℝ, 0 < L → ∀ w : ℝ, R * |w| < 1 → ∀ i,
      Nonempty (CompactTests G.net (constantArm R L w i))) :
    OpeningRate G R := by
  obtain ⟨e,he,hs⟩ := d.scales
  have hn := tendsto_add_atTop_nat 1
  exact OpeningRate.of_families v hJ hd hz (τ := fun n => shoulder (n+1))
    (k := fun n => velocity R (n+1)) d.radius
    (fun n => ⟨velocity_pos d.radius (Nat.succ_pos n),subluminal d.radius (Nat.succ_pos n)⟩)
    ((mean_limit R).comp hn) (he.comp hn)
    (fun n => (hs (n+1) (Nat.succ_pos n)).map fun p => p.family) ht

end Entropy.Pulse.SharedRows

namespace GNS

open Spectrum Metric

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

theorem completed_constant_tests {r L k : ℝ} (hr : 0 < r) (hL : 0 ≤ L) (hk : r * |k| < 1)
    (i : Bool) :
    Nonempty (CompactTests (completedGround hμ hR).net (constantArm r L k i)) := by
  let D := canonical (ν := ν) hμ
  apply D.constant_tests (ν := ν) (S := (completedKinematics hμ hR).system) hμ
    (Wick.orientedPlane hμ hR) _ (completed_covariant hμ hR) (completedGround hμ hR).locality
    hr hL hk i
  intro z t _
  change (completedGround hμ hR).net.alg _ = _
  rw [completed_disk hμ hR (plane_locality hμ hR), physicalPlane_eq hμ hR D,
    Function.comp_apply, D.openNet_eq isOpen_ball]

theorem completed_openingRate (hs : TrialRows hμ hR)
    (hz : NetSaturation (vacuum R) (planeNet (completedGround hμ hR).net) (physicalStrip μ)) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), OpeningRate (completedGround hμ hR) r := by
  unfold TrialRows at hs
  filter_upwards [hs,hz] with r hd he
  exact hd.openingRate (completed_reflection hμ hR) he.2.1 he.2.2.1
    (fun _ hL _ hk => completed_constant_tests hμ hR hd.radius hL.le hk)

end GNS
end UniqueCFT
end
