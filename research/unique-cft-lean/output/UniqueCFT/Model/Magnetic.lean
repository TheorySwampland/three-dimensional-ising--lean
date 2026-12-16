module

public import UniqueCFT.Model.PlaneLocality
public import UniqueCFT.Model.Conclusion
public import UniqueCFT.Conformal.Magnetic.WholeScale
public import UniqueCFT.Conformal.Diamond.ConeComparison
import IsingI.Uniqueness

/-!
# A physical test for fixed tangents

The completed magnetic net and all modular operators below are built
from the prescribed Wightman reconstruction. No extra geometric or
analytic datum is required once the two angular estimates are known.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy.Planar GNS.Spectrum Diamond.Future
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)

theorem scale_of_diamond_heights (hH : Magnetic.WindowHeights hμ hR) :
    ∃ Δ : ℝ, IsScaleCovariant μ Δ := by
  obtain ⟨K,hK⟩ := exists_kernel (ν := ν) hμ
  let D := canonical (ν := ν) hμ
  have hp := GNS.plane_locality hμ hR
  rw [GNS.PlaneCommutation, GNS.physicalPlane_eq hμ hR D] at hp
  exact Magnetic.scale_of_window_heights hμ hK hR D hp hH

theorem fixed_of_diamond_heights (hH : Magnetic.WindowHeights hμ hR) :
    IsFixedTangent p μ :=
  (fixed_iff_scale_covariant (ν := ν) hμ).mpr (scale_of_diamond_heights hμ hR hH)

theorem fixed_of_probe_comparison
    (h : ∀ (ρ : ℝ) (hρ : 0 < ρ), ProbeComparison hμ hR (L := 2*ρ) (by positivity) ρ) :
    IsFixedTangent p μ :=
  fixed_of_diamond_heights hμ hR (Magnetic.windowHeights_of_all hμ hR
    (fun ρ hρ => (h ρ hρ).completed le_rfl))

theorem conformal_of_diamond_heights (hH : Magnetic.WindowHeights hμ hR) :
    IsNonGaussianQuantumField μ R ∧ ∃ Δ : ℝ, IsConformalField μ Δ ∧ 1/2 < Δ ∧ Δ < 3/4 := by
  obtain ⟨Δ,hΔ⟩ := scale_of_diamond_heights hμ hR hH
  obtain ⟨K,hK⟩ := exists_kernel (ν := ν) hμ
  refine ⟨?_, Δ, conformal_field_of_scale_limit (ν := ν) hμ hΔ,
    TwoPoint.strict_dimension_bounds hμ hΔ hK⟩
  obtain ⟨_,_,h⟩ := tangent_quantum_field (ν := ν) hμ
  exact IsingI.reconstruction_eq hR h.reconstruction ▸ h

end UniqueCFT
end
