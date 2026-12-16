module

public import UniqueCFT.Model.ThinPlane
public import UniqueCFT.Conformal.Pressure.Variation.Plate

/-! The affine price at the prescribed reconstruction. At a balanced
tangent both the isolated cost and the vanishing charge are supplied
by the same sequence of critical lattice laws. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short
open Entropy Entropy.Planar Entropy.Pulse Entropy.Pulse.Variation Entropy.PulseWord.Algebra
open GNS.Spectrum QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {α : ℝ} {μ : FieldLaw}
    {t mesh : ℕ → ℝ} {y x w : ℝ} {R : WightmanFamily 2} {g f : Profile}

theorem GNS.completed_affine (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hR : IsWightmanReconstruction μ R) (D : CutData (completedKinematics hμ hR).system)
    (hc : IsolatedCost (GNS.vacuum R) (planeNet (completedGround hμ hR).net))
    (ht : ThinRange (GNS.vacuum R) (planeNet (completedGround hμ hR).net)) :
    AffinePrices (completedGround hμ hR) := by
  let M := canonical (ν := ν) hμ
  intro w g f hg hf
  exact (completed_thin_plane hμ hR ht).affine D (vacuum_information R)
    (completed_horizontal hμ hR) (completed_rigid hμ hR)
    (M.propagates (ν := ν) hμ (Wick.orientedPlane hμ hR) (represented_disk hμ hR M)
      (completed_covariant hμ hR))
    (fun ho σ hs => completed_slice_tests hμ hR ho σ hs) hc hg hf

namespace BalancedTangent

variable (h : BalancedTangent ν p α t μ y x) (hR : IsWightmanReconstruction μ R)
    (hα : 0 < α) (ha : α < 1/2)

include hα ha

theorem affine : AffinePrices (completedGround h.field hR) := by
  intro w g f hg hf
  exact GNS.completed_affine h.field hR (h.cuts hR hα ha) (h.isolated_cost hR hα ha)
    (h.thin_control hR hα ha).range hg hf

theorem affine_price (hg : AffineRemote w g) (hf : Small w f) :
    let N := (completedGround h.field hR).net
    let P := Aperture.piece N w f
    let Q := Aperture.piece N w 0
    chargeAt (GNS.vacuum R) P Q (N.alg (leftover w g)) =
      chargeAt (GNS.vacuum R) P Q (N.alg (leftover w 0)) ∧
    chargeAt (GNS.vacuum R) P Q (N.alg (leftover w 0)) ≠ ⊤ := by
  obtain ⟨d⟩ := h.affine hR hα ha hg hf
  have hi : Aperture.piece (completedGround h.field hR).net w f ≤
      Aperture.piece (completedGround h.field hR).net w 0 :=
    cap_anti (Pressure.oppositeCut_mono _ hf.nonneg) _
  exact ⟨d.eq (GNS.vacuum_information R) hi,d.finite (GNS.vacuum_information R) hi⟩

end BalancedTangent

end UniqueCFT
end
