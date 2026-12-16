module

public import UniqueCFT.Conformal.Deformation.Silent
public import UniqueCFT.Conformal.Deformation.StageGrid
public import UniqueCFT.Conformal.Deformation.CoverQuiet
public import UniqueCFT.Conformal.ObservationBoundCellProfile

/-! Interior silence for physical observations. The ambient spatial
measure can already be restricted to a chart. One fixed image and buffer
are used through the microscopic limit, even when the Gaussian report
and the free box vary with the mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open Tiling Metric Set QFTInfra.Foundation QFTModel.Ising3D MeasureTheory Sampling Filter

variable {R Q w r M B τ Δ : ℝ} {b c z x₀ : Space} {φ ψ dose : Space → ℝ}
    {ν : CriticalState} {p : NormalizationTest} {ρ : Measure Space} {i : Site}

theorem PatchStep.image_bounded (h : PatchStep R w B z b c x₀ φ ψ) (hr : w ≤ r) :
    patchImage w r x₀ 0 (patchMap z b c φ) ⊆
      closedBall 0 (‖scaledMap r x₀ 0 (patchMap z b c φ) 0‖ + 4 * w / r) := by
  intro x hx
  have hd := mem_ball.mp (h.image_subset hr 0 hx)
  rw [dist_eq_norm] at hd
  rw [mem_closedBall, dist_zero_right, add_comm _ (4 * w / r)]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add_left hd.le _)

namespace RegularStage

variable (u : RegularStage Q z b c φ) (h : PatchStep R w B z b c x₀ φ ψ)
include u h

/-- An almost-everywhere physical profile suffices, including profiles
vanishing on the unrevealed set. -/
theorem silent_of_patchProfile {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hQ : R ≤ Q) (hr : w ≤ r) (P : Grid M⁻¹) (hm : (r * M)⁻¹ < τ)
    (hd : ∀ᵐ x ∂ρ, dose x ≠ 0 → ‖x - z‖ ≤ Q)
    (L : E →ₗᵢ[ℝ] Lp ℝ 2 (ρ.restrict (ball x₀ (2 * w))ᶜ)) (a : E)
    (ha : ⇑(L a) =ᵐ[ρ.restrict (ball x₀ (2 * w))ᶜ] Spin.patchProfile ν p Δ P dose z b c φ i)
    (hi : latticePoint (r * M)⁻¹ i ∈ Probe.buffer
      (patchImage w r x₀ 0 (patchMap z b c φ)) τ) : a = 0 := by
  refine u.silent_direction h hQ hr P hm L a ?_ hi
  filter_upwards [ha, ae_restrict_of_ae hd] with x hx hd'
  rw [hx]
  intro hn
  constructor
  · exact hd' (fun hz => hn (by simp [Spin.patchProfile, hz]))
  · by_contra hh
    exact hn (by simp [Spin.patchProfile, hh])

theorem silent_restrict (hQ : R ≤ Q) (hr : w ≤ r) (P : Grid M⁻¹) (hm : (r * M)⁻¹ < τ)
    (hd : ∀ᵐ x ∂ρ, dose x ≠ 0 → ‖x - z‖ ≤ Q)
    {W : Submodule ℝ (Lp ℝ 2 ρ)} (a : W)
    (ha : ⇑a.val =ᵐ[ρ] Spin.patchProfile ν p Δ P dose z b c φ i)
    (hi : latticePoint (r * M)⁻¹ i ∈ Probe.buffer
      (patchImage w r x₀ 0 (patchMap z b c φ)) τ) :
    restrictVector W (ball x₀ (2 * w))ᶜ a = 0 :=
  u.silent_of_patchProfile h hQ hr P hm hd (restrictedSpace W _).subtypeₗᵢ _
    ((restrictVector_ae W _ a).trans (ae_restrict_of_ae ha)) hi

variable {μ : FieldLaw} {f : RealTest} {s : Scale}
    (G : Spin.AlignedGrid ν p μ Δ f s)
    {W : ℕ → Submodule ℝ (Lp ℝ 2 ρ)} {v : ∀ n, ↥(G.sites n) → W n}

theorem eventually_silent (hQ : R ≤ Q) (hr : w ≤ r)
    (hd : ∀ᵐ x ∂ρ, dose x ≠ 0 → ‖x - z‖ ≤ Q)
    (hv : ∀ᶠ n in atTop, ∀ i, ⇑(v n i).val =ᵐ[ρ]
      Spin.patchProfile ν p Δ (G.sampler n) dose z b c φ i.val)
    (τ : ℝ) (hτ : 0 < τ) :
    ∀ᶠ n in atTop, ∀ i : ↥(G.sites n), latticePoint (r * G.m n)⁻¹ i.val ∈ Probe.buffer
      (patchImage w r x₀ 0 (patchMap z b c φ)) τ →
      restrictVector (W n) (ball x₀ (2 * w))ᶜ (v n i) = 0 := by
  have ht : Tendsto (fun n => r * G.m n) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp G.large).const_mul_atTop (h.scale.width.trans_le hr)
  filter_upwards [hv, (tendsto_inv_atTop_zero.comp ht).eventually_lt_const hτ] with n hn hm
  exact fun i hi => u.silent_restrict h hQ hr (G.sampler n) hm hd _ (hn i) hi

/-- The observation along the exterior directions is silent in every
fixed interior buffer once the mesh is fine enough. The ambient domains
may then exhaust the lattice at any prescribed faster rate. -/
theorem eventually_quiet (hQ : R ≤ Q) (hr : w ≤ r)
    (hd : ∀ᵐ x ∂ρ, dose x ≠ 0 → ‖x - z‖ ≤ Q)
    (hv : ∀ᶠ n in atTop, ∀ i, ⇑(v n i).val =ᵐ[ρ]
      Spin.patchProfile ν p Δ (G.sampler n) dose z b c φ i.val)
    {D : ℕ → Finset Site}
    (hD : ∀ᶠ n in atTop, ∀ i : Site, latticePoint (r * G.m n)⁻¹ i ∈
      patchImage w r x₀ 0 (patchMap z b c φ) → i ∈ D n) :
    ∀ τ : ℝ, 0 < τ → ∀ᶠ n in atTop,
      Probe.Quiet (patchImage w r x₀ 0 (patchMap z b c φ)) τ (r * G.m n)
        (Spin.boxArray (D n) (fun i => restrictVector (W n) (ball x₀ (2 * w))ᶜ (v n i))) :=
  eventually_boxArray_quiet_seq (E := fun n => ↥(restrictedSpace (W n) (ball x₀ (2 * w))ᶜ))
    (S := G.sites) (R := fun n => r * G.m n)
    (a := fun n i => restrictVector (W n) (ball x₀ (2 * w))ᶜ (v n i))
    (u.eventually_silent h G hQ hr hd hv) hD

end RegularStage
end UniqueCFT.Observation.Deformation
end
