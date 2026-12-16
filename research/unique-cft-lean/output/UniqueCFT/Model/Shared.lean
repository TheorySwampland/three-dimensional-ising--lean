module

public import UniqueCFT.Model.Cut
public import UniqueCFT.Model.Rows
public import UniqueCFT.Model.WindowSlope

/-! One and the same family of short physical trials feeds both the
saturation argument and the ray-cut identity. The arbitrary-radius
geometric conclusion is independent of the exceptional set. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Set MeasureTheory Entropy Entropy.Sweep Entropy.Pulse Entropy.Planar
open Geometry.Wedge Geometry.RayCut GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {t : ℕ → ℝ} {α x y : ℝ}

namespace GNS

variable (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)

def TrialRows : Prop :=
  ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
    SharedRows (completedGround hμ hR) (vacuum_information R) r (physicalStrip μ (2*r))

theorem physical_propagation : Propagates (completedGround hμ hR).net := by
  let D := canonical (ν := ν) hμ
  exact D.propagates (ν := ν) hμ (Wick.orientedPlane hμ hR) (represented_disk hμ hR D)
    (completed_covariant hμ hR)

end GNS

namespace BalancedTangent

theorem shared (h : BalancedTangent ν p α t μ y x) (hR : IsWightmanReconstruction μ R)
    (hα : 0 < α) (ha : α < 1/2) (hs : GNS.TrialRows h.field hR) :
    let N := (completedGround h.field hR).net
    y = x ∧ NetSaturation (GNS.vacuum R) (planeNet N) (physicalStrip μ) ∧
      ∀ u w : ℝ, 0 < u → 0 < w → N.alg (tube u u w) = N.cut (quad u⁻¹) := by
  rw [GNS.TrialRows, ← GNS.reconstructed_strip h.field hR] at hs
  obtain ⟨hu,ht⟩ := GNS.completed_rows h.field hR hs
  obtain ⟨he,hz⟩ := h.completed_saturation hα hR hu
  rw [GNS.reconstructed_strip h.field hR] at hz
  exact ⟨he, hz, fun _ _ => h.ray_cut hα hR (h.cuts hR hα ha) hu ht⟩

end BalancedTangent

end UniqueCFT
end
