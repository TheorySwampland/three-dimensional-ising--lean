module

public import UniqueCFT.Model.RailPrice
public import UniqueCFT.Model.RailMotion
public import UniqueCFT.Model.ShortBudget
public import UniqueCFT.Conformal.Pressure.Budget.LocalRoom
public import UniqueCFT.Conformal.Pressure.LowerRoom
public import UniqueCFT.Conformal.Pressure.RemoteRoom
public import UniqueCFT.Conformal.Pressure.Remote
public import UniqueCFT.Conformal.Pressure.PlanarWindow
public import UniqueCFT.Entropy.Pulse.RailSchedule

/-!
# All guarded rails on one physical net

The lower and remote openings and the unbounded plain opening are
transported from the upper one. The finite-window comparison is made
on a lattice realization of the same magnetic tangent.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Geometry.Wedge Entropy Entropy.Pulse Entropy.Planar
open Entropy.Pressure Entropy.Pressure.Budget GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {r : ℝ} {R : WightmanFamily 2}

namespace GNS

variable {mesh : ℕ → ℝ} (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hR : IsWightmanReconstruction μ R)
    (hc : IsolatedCost (vacuum R) (planeNet (completedGround hμ hR).net))

def completed_cuts (hc : IsolatedCost (vacuum R) (planeNet (completedGround hμ hR).net)) :
    CutData (completedKinematics hμ hR).system :=
  completedCutData hμ hR (completed_generic hμ hR hc)

include hc

theorem completed_rail_tests (a L : ℝ) : RailTests (completedGround hμ hR).net a L :=
  RailTests.of_system (completed_cuts hμ hR hc) (completed_local hμ hR)
    (completed_reflection hμ hR)

theorem completed_upper_room {a : ℝ} (hcmp : Comparison (completedGround hμ hR) a) :
    UpperRoom (completedGround hμ hR) a :=
  hcmp.local_room (vacuum_information R) (completed_local hμ hR)
    (completed_horizontal hμ hR) hc (completed_cuts hμ hR hc)
    (completed_rail_tests hμ hR hc a)

theorem completed_rail_room {a : ℝ} (hcmp : Comparison (completedGround hμ hR) a)
    (L : ℝ) : RailRoom (completed_cuts hμ hR hc) a L := by
  have hu : UpperRoom (completedGround hμ hR) a := completed_upper_room hμ hR hc hcmp
  have hv := (vacuum_information R).unit
  exact ⟨fun e => hu e, fun e => lower_room (completed_cuts hμ hR hc) hv hu e,
    fun {i _} _ => remote_room (completed_cuts hμ hR hc) hv (completed_horizontal hμ hR)
      hu i.val⟩

theorem completed_rail_schedule (r : ℝ) (hcmp : Comparison (completedGround hμ hR) (2*r)) :
    RailSchedule (completedGround hμ hR).net (vacuum R) r := by
  let D := canonical (ν := ν) hμ
  let C := completed_cuts hμ hR hc
  let e := Wick.orientedPlane hμ hR
  have hd := represented_disk hμ hR D
  have he := Wick.orientedPlane_vacuum hμ hR
  have hv := (vacuum_information R).unit
  have hw := completed_rail_room hμ hR hc hcmp
  obtain ⟨_,_,⟨z⟩⟩ := UniqueCFT.Transfer.exists_realization (ν := ν) hμ
  refine ⟨(completedGround hμ hR).locality,(completedGround hμ hR).cyclic,
    completed_rail_tests hμ hR hc (2*r),fun L => ?_⟩
  have hL := WindowRoom.of_rooms C z D e he hd (hw L) (RailRoom.plain hw hv)
  exact hL.physical (ν := ν) D hμ e hd (completed_reflection hμ hR)
    (completed_rail_motion hμ hR r) hv

end GNS

namespace BalancedTangent

variable {α x y : ℝ} {t : ℕ → ℝ}
    (h : BalancedTangent ν p α t μ y x) (hR : IsWightmanReconstruction μ R)
    (hα : 0 < α) (ha : α < 1/2)

include hα ha

theorem rail_room (a L : ℝ) : RailRoom (h.cuts hR hα ha) a L :=
  GNS.completed_rail_room h.field hR (h.isolated_cost hR hα ha) (h.comparison hR hα ha a) L

theorem rail_schedule (r : ℝ) :
    RailSchedule (completedGround h.field hR).net (GNS.vacuum R) r :=
  GNS.completed_rail_schedule h.field hR (h.isolated_cost hR hα ha) r
    (h.comparison hR hα ha (2*r))

end BalancedTangent

end UniqueCFT
end
