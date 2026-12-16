module

public import UniqueCFT.Model.PlaneLocality
public import UniqueCFT.Model.WindowTrial
public import UniqueCFT.Geometry.Pulse.Dilation
public import UniqueCFT.Conformal.Spectrum.ScaleImage
public import UniqueCFT.Entropy.Contact.Scale

/-! A scale-covariant weak limit acts by genuine dilations on the
completed spacetime net. The inverse unitary acts on the preimages
of windows appearing in the contact comparison. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Geometry.Wedge Geometry.Pulse Entropy.Pulse Entropy.Sweep Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a : ℕ → ℝ} {R : WightmanFamily 2} {Δ : ℝ}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)
    (hs : IsScaleCovariant μ Δ)

include hs

theorem reconstructed_scale (r : ℝ) (hr : 0 < r) :
    PlanarMap (vacuum R) (planeNet (completedGround hμ hR).net)
      (planeNet (completedGround hμ hR).net) (fun z => r • z) := by
  let V := Diamond.dilationUnitary hR hs r
  have hv : V (vacuum R) = vacuum R := Diamond.dilationUnitary_vacuum hR hs r
  have hl : Edge.Relabel R V (Edge.scaleLetter Δ (Real.log r)) :=
    Diamond.scaleGroup_vector hR hs _
  refine ⟨V⁻¹,?_,?_⟩
  · exact (congrArg V.symm hv.symm).trans (V.symm_apply_apply _)
  intro A ho _
  have hu := ho.preimage (show Continuous (fun z : ℂ => r • z) by fun_prop)
  have hh := Completion.scale V hl hμ hR (develop ((fun z => r • z) ⁻¹' A))
  rw [Real.exp_log hr,develop_image_preimage hr.ne'] at hh
  rw [planeNet_open _ hu,planeNet_open _ ho,← hh,conjugate_inv]

theorem physicalPlane_scale (r : ℝ) (hr : 0 < r) :
    PlanarMap (vacuum R) (physicalPlane hμ hR) (physicalPlane hμ hR) (fun z => r • z) := by
  rw [← reconstructed_plane]
  exact reconstructed_scale hμ hR hs r hr

end UniqueCFT.GNS
end
