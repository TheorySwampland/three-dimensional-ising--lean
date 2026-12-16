module

public import UniqueCFT.Model.Isolated
public import UniqueCFT.Model.Ray
public import UniqueCFT.Conformal.Modular.Table.DiskSeam
public import UniqueCFT.Conformal.Notch.Result
public import UniqueCFT.Lattice.Planar.Notch.Curve
public import UniqueCFT.Lattice.Planar.Notch.Outer

/-!
# The actual cut system of a balanced tangent

The lattice cap estimate supplies the finite aperture needed for every
bounded roof. Disk rejoining is simultaneous for all pulse parameters
at almost every radius.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory Set Metric Entropy Entropy.Sweep Entropy.Pulse Entropy.Planar
open Geometry.Wedge Geometry.Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {α : ℝ} {μ : FieldLaw}
    {t : ℕ → ℝ} {y x : ℝ} {R : WightmanFamily 2}

namespace GNS

variable {a : ℕ → ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

theorem represented_disk (D : Records μ) (z : ℂ) (r : ℝ) (_hr : 0 < r) :
    (completedGround hμ hR).net.alg (develop (ball z r)) =
      represent (Wick.orientedPlane hμ hR) (D.net (ball z r)) := by
  rw [completed_disk hμ hR (plane_locality hμ hR), physicalPlane_eq hμ hR D,
    Function.comp_apply, D.openNet_eq isOpen_ball]

theorem completed_generic (hc : IsolatedCost (vacuum R) (planeNet (completedGround hμ hR).net)) :
    ∀ f, Roof f → GenericPlane (completedGround hμ hR).net f := by
  let D := canonical (ν := ν) hμ
  refine Notch.generic (completedKinematics hμ hR) (completed_covariant hμ hR)
    (vacuum_information R).unit (completed_local hμ hR) ?_ ?_ ?_ (Notch.windows_of_isolated hc)
  · rw [reconstructed_plane hμ hR, physicalPlane_eq hμ hR D]
    exact D.notch_removable (ν := ν) hμ (Wick.orientedPlane hμ hR)
  · rw [reconstructed_plane hμ hR, physicalPlane_eq hμ hR D]
    exact D.notch_outer (ν := ν) hμ (Wick.orientedPlane hμ hR)
  · rw [reconstructed_plane hμ hR]
    intro U S _ _ ha
    exact physicalPlane_le hμ hR (plane_locality hμ hR) ha

end GNS

namespace BalancedTangent

variable (h : BalancedTangent ν p α t μ y x) (hR : IsWightmanReconstruction μ R)
    (hα : 0 < α) (ha : α < 1/2)

def cuts (hα : 0 < α) (ha : α < 1/2) : CutData (completedKinematics h.field hR).system :=
  completedCutData h.field hR
    (GNS.completed_generic h.field hR (h.isolated_cost hR hα ha))

include hα ha

theorem disk_seams :
    let N := (completedGround h.field hR).net
    ∀ᵐ r : ℝ, ∀ w τ k, Speed r w τ k → RailMotion N (GNS.vacuum R) r →
      ∀ u : Frames N (GNS.vacuum R) w τ k, DiskSeam u r := by
  let D := canonical (ν := ν) h.field
  exact D.disk_seam_of_plane (ν := ν) h.field (Wick.orientedPlane h.field hR)
    (GNS.represented_disk h.field hR D) (h.cuts hR hα ha) (completedGround h.field hR).cyclic
    (GNS.completed_reflection h.field hR)

end BalancedTangent

end UniqueCFT
end
