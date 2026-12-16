module

public import UniqueCFT.Model.RangeBudget
public import UniqueCFT.Model.RailTube
public import UniqueCFT.Conformal.Pressure.Variation.PhysicalPrice

/-! At a balanced tangent the physical marked-arm prices follow
from the measured cap and thin-window bounds in the same field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Geometry.Wedge Entropy Entropy.Pulse Entropy.Planar Entropy.Pulse.Variation
open GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {mesh t : ℕ → ℝ} {x y α r δ τ k : ℝ} {R : WightmanFamily 2}

namespace GNS

variable (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hR : IsWightmanReconstruction μ R)

theorem completed_path_tests (s : Speed r δ τ k) (side : Bool) (w : PulseWord.Path) :
    Nonempty (CompactTests (completedGround hμ hR).net (pathArm r δ τ k side w)) := by
  let D := canonical (ν := ν) hμ
  exact D.path_tests (ν := ν) (S := (completedKinematics hμ hR).system) hμ
    (Wick.orientedPlane hμ hR) (represented_disk hμ hR D) (completed_covariant hμ hR)
    (completedGround hμ hR).locality s side w

theorem completed_side_prices
    (hc : IsolatedCost (vacuum R) (planeNet (completedGround hμ hR).net))
    (ht : ThinRange (vacuum R) (planeNet (completedGround hμ hR).net))
    {u : Frames (completedGround hμ hR).net (vacuum R) δ τ k}
    (d : RailSchedule (completedGround hμ hR).net (vacuum R) r)
    (c : DiskSeam u r) (V : RailMotion (completedGround hμ hR).net (vacuum R) r)
    (s : Speed r δ τ k) : SidePrices (completedKinematics hμ hR) (vacuum_information R) c V s := by
  let D := completed_cuts hμ hR hc
  intro l w b f a hw hf hu ha
  exact Variation.side_prices D (vacuum_information R) c V s d
    (completed_local_test_of_range hμ hR D ht hc _) (completed_path_tests hμ hR s)
    (completed_gluing hμ hR s u) hw hf hu ha

end GNS

theorem BalancedTangent.side_prices (h : BalancedTangent ν p α t μ y x)
    (hR : IsWightmanReconstruction μ R) (hα : 0 < α) (ha : α < 1/2)
    {u : Frames (completedGround h.field hR).net (GNS.vacuum R) δ τ k}
    (s : Speed r δ τ k) (V : RailMotion (completedGround h.field hR).net (GNS.vacuum R) r)
    (c : DiskSeam u r) :
    SidePrices (completedKinematics h.field hR) (GNS.vacuum_information R) c V s := by
  intro l w b f a hw hf hu hp
  exact GNS.completed_side_prices h.field hR (h.isolated_cost hR hα ha)
    (h.thin_control hR hα ha).range (h.rail_schedule hR hα ha r) c V s hw hf hu hp

end UniqueCFT
end
