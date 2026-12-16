module

public import UniqueCFT.Conformal.Deformation.SilentProfile
public import UniqueCFT.Conformal.Deformation.PathSplit

/-! An entire observation path can be split along any of its active
patches. The unchanged model on the exterior has vanishing directions
in the deep interior, even when the input and model masks differ. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation.SpatialPath

open Tiling Metric Set QFTInfra.Foundation QFTModel.Ising3D MeasureTheory Filter

variable {R Q w r B Δ : ℝ} {b c z x₀ : Space} {φ ψ dose : Space → ℝ}
    {ν : CriticalState} {p : NormalizationTest} {ρ : Measure Space}
    {μ : FieldLaw} {f : RealTest} {s : Scale} {t : ℕ}
    {G : Spin.AlignedGrid ν p μ Δ f s} (X : SpatialPath ρ G.sites)
    {I : ℕ → Type} (F : ∀ n, SpatialFamily ρ (I n))

theorem patch_agrees (G : Spin.AlignedGrid ν p μ Δ f s)
    (X : SpatialPath ρ G.sites) (h : PatchStep R w B z b c x₀ φ ψ)
    (hv : ∀ n i, X.profile t n i =ᵐ[ρ] Spin.patchProfile ν p Δ (G.sampler n) dose z b c φ i.val)
    (hv' : ∀ n i, X.profile (t + 1) n i =ᵐ[ρ]
      Spin.patchProfile ν p Δ (G.sampler n) dose z b c ψ i.val) (n : ℕ) (i : ↥(G.sites n)) :
    X.profile t n i =ᵐ[ρ.restrict (ball x₀ (2 * w))ᶜ] X.profile (t + 1) n i := by
  filter_upwards [ae_restrict_of_ae (hv n i), ae_restrict_of_ae (hv' n i),
    ae_restrict_mem measurableSet_ball.compl] with x hx hy ho
  have he := not_lt.mp (mt mem_ball.mpr ho)
  rw [dist_eq_norm] at he
  have hs := h.support x (by linarith [h.scale.width])
  rw [hx, hy]
  simp only [Spin.patchProfile, patchMap, patchWeight, hs]
  congr 1

theorem eventually_quiet
    (ht : t ≤ X.count) (u : RegularStage Q z b c φ) (h : PatchStep R w B z b c x₀ φ ψ)
    (hQ : R ≤ Q) (hr : w ≤ r) (hd : ∀ᵐ x ∂ρ, dose x ≠ 0 → ‖x - z‖ ≤ Q)
    (hv : ∀ n i, X.profile t n i =ᵐ[ρ] Spin.patchProfile ν p Δ (G.sampler n) dose z b c φ i.val)
    {D : ℕ → Finset Site}
    (hD : ∀ᶠ n in atTop, ∀ i : Site, latticePoint (r * G.m n)⁻¹ i ∈
      patchImage w r x₀ 0 (patchMap z b c φ) → i ∈ D n) :
    ∀ τ : ℝ, 0 < τ → ∀ᶠ n in atTop,
      Probe.Quiet (patchImage w r x₀ 0 (patchMap z b c φ)) τ (r * G.m n)
        (Spin.boxArray (D n) (X.part F (ball x₀ (2 * w))ᶜ t n)) :=
  u.eventually_quiet h G (W := fun n => (X.family F n).span) (v := X.site F t) hQ hr hd
    (Eventually.of_forall fun n i => (X.site_ae F ht n i).trans (hv n i)) hD

end UniqueCFT.Observation.Deformation.SpatialPath
end
