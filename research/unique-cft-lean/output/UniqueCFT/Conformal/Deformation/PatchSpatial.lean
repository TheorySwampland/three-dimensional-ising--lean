module

public import UniqueCFT.Conformal.Deformation.PatchPairing
public import UniqueCFT.Conformal.Deformation.PatchSignal
public import UniqueCFT.Conformal.Probe.Experiment

/-! Spatial realization of the actual finite free-box experiment at a
single patch. Both mixed and diagonal pairings use the same physical
change of variables, without comparing laws on the exterior coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open MeasureTheory Metric QFTInfra.Foundation QFTModel.Ising3D Sampling Overlap Contact
open Lattice.Collision

variable {B F : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ν : CriticalState} {p : NormalizationTest} {S : Finset Site}
    {Δ M r w : ℝ} {P : Grid M⁻¹} {z b c x₀ : Point 2}
    {φ ψ dose : Point 2 → ℝ} {ρ : Measure (Point 2)} {T : Set (Point 2)}

/-- The outside data and the true interior input are arbitrary. This
step uses only the two model profiles inside the active physical ball. -/
theorem boxExperiment_spatial (D : Finset Site) (a u : ↥S → B) {b₀ b₁ : ↥S → F} (g : ↥S → F)
    (hr : 0 < r) (hP : P.site = evenSite M) (hT : MeasurableSet T) (hρ : ρ = volume.restrict T)
    (hd : Measurable dose) (hφ : Measurable φ) (hψ : Measurable ψ)
    (L : F →ₗᵢ[ℝ] Lp ℝ 2 (ρ.restrict (ball x₀ (2 * w))))
    (h₀ : ∀ i : ↥S, ⇑(L (b₀ i)) =ᵐ[ρ.restrict (ball x₀ (2 * w))]
      Spin.patchProfile ν p Δ P dose z b c φ i.val)
    (h₁ : ∀ i : ↥S, ⇑(L (b₁ i)) =ᵐ[ρ.restrict (ball x₀ (2 * w))]
      Spin.patchProfile ν p Δ P dose z b c ψ i.val)
    (hc₀ : ∀ x ∈ T, dose x ≠ 0 → P.site (patchMap z b c φ x) ∈ S)
    (hc₁ : ∀ x ∈ T, dose x ≠ 0 → P.site (patchMap z b c ψ x) ∈ S) :
    (boxExperiment D a u b₀ b₁ g).Spatial (volume.restrict (patchRegion w r))
      (Probe.profile (field ν D (r * M))
        (Probe.line (scaledMap r x₀ 0 (patchMap z b c φ)) (scaledMap r x₀ 0 (patchMap z b c ψ)))
        (fun y => cellScale ν p Δ r M * amplitude r Δ (T.indicator dose) z b c x₀ φ y) 0)
      (Probe.profile (field ν D (r * M))
        (Probe.line (scaledMap r x₀ 0 (patchMap z b c φ)) (scaledMap r x₀ 0 (patchMap z b c ψ)))
        (fun y => cellScale ν p Δ r M * amplitude r Δ (T.indicator dose) z b c x₀ ψ y) 1) := by
  let f₀ := patchMap z b c φ
  let f₁ := patchMap z b c ψ
  let A₀ := amplitude r Δ (T.indicator dose) z b c x₀ φ
  let A₁ := amplitude r Δ (T.indicator dose) z b c x₀ ψ
  have he₀ (σ : Spin.Pattern D) (x : Point 2) :=
    (patchSignal_scaled ν p Δ P dose z b c x₀ φ T hr σ x).trans
      (cellProfile_zero ν p Δ hr hP D A₀ f₀ f₁ x₀ σ x)
  have he₁ (σ : Spin.Pattern D) (x : Point 2) :=
    (patchSignal_scaled ν p Δ P dose z b c x₀ ψ T hr σ x).trans
      (cellProfile_one ν p Δ hr hP D A₁ f₀ f₁ x₀ σ x)
  have hξ := boxSignal_patch_ae D hT hρ L h₀ hc₀
  have hη := boxSignal_patch_ae D hT hρ L h₁ hc₁
  refine ⟨?_, ?_, patch_pairing hr hT hρ L hξ hξ he₀ he₀,
    patch_pairing hr hT hρ L hξ hη he₀ he₁, patch_pairing hr hT hρ L hη hη he₁ he₁⟩
  · intro σ
    unfold Probe.profile
    simp only [Probe.line_zero]
    exact ((amplitude_measurable r Δ (hd.indicator hT) z b c x₀ hφ).const_mul _).mul
      ((measurable_field ν D (r * M) σ).comp
        (scaledMap_measurable r x₀ 0 (patchMap_measurable z b c hφ)))
  · intro σ
    unfold Probe.profile
    simp only [Probe.line_one]
    exact ((amplitude_measurable r Δ (hd.indicator hT) z b c x₀ hψ).const_mul _).mul
      ((measurable_field ν D (r * M) σ).comp
        (scaledMap_measurable r x₀ 0 (patchMap_measurable z b c hψ)))

end UniqueCFT.Observation.Deformation
end
