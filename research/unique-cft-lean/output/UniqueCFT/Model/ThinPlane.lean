module

public import UniqueCFT.Model.RailSection
public import UniqueCFT.Conformal.Pressure.ThinRectangle

/-! On the completed magnetic plane, the pair of opposite estimates
uses only the vanishing of fixed-width charges. The seam and exterior
are supplied by the open record net of the same subsequential law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short
open Entropy Entropy.Planar Entropy.Pulse Entropy.PulseWord.Algebra GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {α : ℝ} {μ : FieldLaw}
    {t mesh : ℕ → ℝ} {y x w : ℝ} {R : WightmanFamily 2} {g f : Profile}

namespace GNS

variable (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hR : IsWightmanReconstruction μ R)

theorem completed_thin_plane (ht : ThinRange (vacuum R) (planeNet (completedGround hμ hR).net)) :
    ThinPlane (completedGround hμ hR) := by
  let M := canonical (ν := ν) hμ
  refine ⟨(vacuum_information R).unit,completed_local hμ hR,?_,?_,ht⟩
  · rw [reconstructed_plane hμ hR,physicalPlane_eq hμ hR M]
    exact M.notch_removable (ν := ν) hμ (Wick.orientedPlane hμ hR)
  · rw [reconstructed_plane hμ hR,physicalPlane_eq hμ hR M]
    exact M.notch_outer (ν := ν) hμ (Wick.orientedPlane hμ hR)

theorem completed_rectangle (D : CutData (completedKinematics hμ hR).system)
    (ht : ThinRange (vacuum R) (planeNet (completedGround hμ hR).net))
    (hg : Remote w g) (hf : Small w f) :
    let N := (completedGround hμ hR).net
    chargeAt (vacuum R) (Aperture.piece N w f) (Aperture.piece N w 0)
      (N.alg (leftover w g)) =
    chargeAt (vacuum R) (Aperture.piece N w f) (Aperture.piece N w 0)
      (N.alg (leftover w 0)) := by
  let M := canonical (ν := ν) hμ
  exact (completed_thin_plane hμ hR ht).rectangle D (vacuum_information R)
    (completed_horizontal hμ hR) (completed_rigid hμ hR)
    (M.propagates (ν := ν) hμ (Wick.orientedPlane hμ hR) (represented_disk hμ hR M)
      (completed_covariant hμ hR))
    (fun ho σ hs => completed_slice_tests hμ hR ho σ hs) hg hf

end GNS

theorem BalancedTangent.thin_plane (h : BalancedTangent ν p α t μ y x)
    (hR : IsWightmanReconstruction μ R) (hα : 0 < α) (ha : α < 1/2) :
    ThinPlane (completedGround h.field hR) :=
  GNS.completed_thin_plane h.field hR (h.thin_control hR hα ha).range

theorem BalancedTangent.rectangle (h : BalancedTangent ν p α t μ y x)
    (hR : IsWightmanReconstruction μ R) (hα : 0 < α) (ha : α < 1/2)
    (hg : Remote w g) (hf : Small w f) :
    let N := (completedGround h.field hR).net
    chargeAt (GNS.vacuum R) (Aperture.piece N w f) (Aperture.piece N w 0)
      (N.alg (leftover w g)) =
    chargeAt (GNS.vacuum R) (Aperture.piece N w f) (Aperture.piece N w 0)
      (N.alg (leftover w 0)) :=
  GNS.completed_rectangle h.field hR (h.cuts hR hα ha) (h.thin_control hR hα ha).range hg hf

end UniqueCFT
end
