module

public import UniqueCFT.Model.WindowScale
public import UniqueCFT.Entropy.Contact.Mobius

/-!
Reflection of the reconstructed plane follows from the interchange of
the two spatial coordinates and an ordinary rotation. A single spherical
inversion on the original record net therefore supplies the remaining
fractional transformations at a scale-covariant tangent.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Sweep Entropy.Pulse Entropy.Planar Spectrum
open UniqueCFT.Geometry Geometry.Wedge Metric Set
open Coupling (globalGerm)
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ComplexConjugate

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

theorem reconstructed_conj :
    PlanarMap (vacuum R) (planeNet (completedGround hμ hR).net)
      (planeNet (completedGround hμ hR).net) (fun z : ℂ => conj z) := by
  let D := canonical (ν := ν) hμ
  let i : Circle := ⟨Complex.I,mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  have he : (fun z : ℂ => conj z) = Wick.planeSwap ∘ rotation i := by
    funext z
    apply Complex.ext <;>
      simp [Wick.planeSwap,rotation_apply,show (i:ℂ) = Complex.I from rfl]
  rw [reconstructed_plane,physicalPlane_eq hμ hR D,← Wick.orientedPlane_vacuum hμ hR]
  apply represent_map
  obtain ⟨u,hu,hg⟩ := (D.openNet_rigid (D.rigid_of_limit (ν := ν) hμ)).rotate i
  let V := Wick.swapTransport hμ
  refine ⟨u*V.motion,show u (V.motion _) = _ by rw [V.vacuum_fixed,hu],?_⟩
  intro E ho hb
  rw [he,preimage_comp,hg _ (ho.preimage Wick.continuous_planeSwap)
    (Wick.planeSwap_isometry.antilipschitzWith.isBounded_preimage hb),
    Wick.swap_net (ν := ν) hμ,conjugate_mul]

theorem fractional_of_record_kelvin (hs : IsScaleCovariant μ Δ) (D : Records μ)
    (hk : ∃ u : Motion (Space globalGerm μ.toMeasure),
      u (Planar.vacuum globalGerm μ.toMeasure) = Planar.vacuum globalGerm μ.toMeasure ∧
      ∀ E : Set ℂ, IsOpen E → Bornology.IsBounded E → 0 ∉ closure E →
        D.openNet (Kelvin.inv ⁻¹' E) = conjugate u (D.openNet E)) :
    PlanarFractional (vacuum R) (planeNet (completedGround hμ hR).net) := by
  apply PlanarFractional.of_kelvin
    (by rw [reconstructed_plane]; exact physicalPlane_rigid hμ hR)
    (reconstructed_scale hμ hR hs) (reconstructed_conj hμ hR)
  obtain ⟨u,hu,h⟩ := hk
  let e := Wick.orientedPlane hμ hR
  rw [reconstructed_plane,physicalPlane_eq hμ hR D,← Wick.orientedPlane_vacuum hμ hR]
  refine ⟨moveUnitary e u,?_,fun E ho hb hz => ?_⟩
  · change e (u (e.symm (e _))) = e _
    rw [e.symm_apply_apply,hu]
  rw [Function.comp_apply,Function.comp_apply,h E ho hb hz,represent_conjugate]

end UniqueCFT.GNS
end
