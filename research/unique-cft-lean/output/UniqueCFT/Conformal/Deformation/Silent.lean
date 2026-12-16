module

public import UniqueCFT.Conformal.Deformation.Stage
public import UniqueCFT.Conformal.Deformation.PatchImage
public import UniqueCFT.Conformal.Probe.Buffer
public import UniqueCFT.Observation.MaskSplit

/-! An exterior report cannot read a lattice point deep in the image of
a patch. The argument uses injectivity on the larger working box and the
sampling error in units of the original observation width. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open Tiling Metric Set QFTInfra.Foundation QFTModel.Ising3D MeasureTheory Sampling

variable {R Q w r M B τ : ℝ} {b c z x x₀ : Space} {φ ψ : Space → ℝ}
    {i : Site}

/-- A point in rescaled coordinates maps back to the physical patch. -/
theorem patchRegion_radius (hr : 0 < r) (hx : x ∈ patchRegion w r) (x₀ : Space) :
    x₀ + r • x ∈ ball x₀ (2 * w) := by
  rw [mem_ball, dist_eq_norm, norm_from_scaled hr, ← lt_div_iff₀' hr]
  simpa only [patchRegion, mem_ball, dist_zero_right] using hx

theorem sample_scaled (hr : 0 < r) (P : Grid M⁻¹) (y : Space) :
    dist (latticePoint (r * M)⁻¹ (P.site y)) (r⁻¹ • y) ≤ (r * M)⁻¹ := by
  have he (j : Site) : latticePoint (r * M)⁻¹ j = r⁻¹ • latticePoint M⁻¹ j := by
    ext k
    simp [latticePoint, mul_assoc, mul_left_comm]
  rw [dist_eq_norm, he, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
    mul_inv]
  exact mul_le_mul_of_nonneg_left (P.close y) (inv_nonneg.mpr hr.le)

namespace RegularStage

variable (u : RegularStage Q z b c φ) (h : PatchStep R w B z b c x₀ φ ψ)
include u h

theorem outside (hQ : R ≤ Q) (hr : w ≤ r) (hx : ‖x - z‖ ≤ Q)
    (ho : x ∉ ball x₀ (2 * w)) :
    r⁻¹ • patchMap z b c φ x ∉ patchImage w r x₀ 0 (patchMap z b c φ) := by
  rintro ⟨y, hy, he⟩
  have hr' := h.scale.width.trans_le hr
  have hb := patchRegion_radius hr' hy x₀
  have hd := patchDomain_radius hr' (patch_inside h.scale.width hr (subset_closure hy)) x₀
  have hn := (h.domain _ hd).trans hQ
  rw [scaledMap, sub_zero] at he
  have he' := congrArg (fun v : Space => r • v) he
  simp only [smul_inv_smul₀ hr'.ne'] at he'
  have hh := u.injOn (by rwa [mem_closedBall, dist_eq_norm])
    (by rwa [mem_closedBall, dist_eq_norm]) he'
  exact ho (hh ▸ hb)

theorem silent (hQ : R ≤ Q) (hr : w ≤ r) (hx : ‖x - z‖ ≤ Q)
    (ho : x ∉ ball x₀ (2 * w)) (P : Grid M⁻¹) (hm : (r * M)⁻¹ < τ)
    (hi : latticePoint (r * M)⁻¹ i ∈ Probe.buffer
      (patchImage w r x₀ 0 (patchMap z b c φ)) τ) :
    P.site (patchMap z b c φ x) ≠ i := by
  intro he
  have hd := hi _ (u.outside h hQ hr hx ho)
  rw [← he] at hd
  exact hm.not_ge (hd.trans (sample_scaled (h.scale.width.trans_le hr) P _))

/-- An arbitrary isometric realization of the exterior record suffices.
Only visibility on the support of its individual directions is used. -/
theorem silent_direction {μ : Measure Space} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hQ : R ≤ Q) (hr : w ≤ r) (P : Grid M⁻¹) (hm : (r * M)⁻¹ < τ)
    (L : E →ₗᵢ[ℝ] Lp ℝ 2 (μ.restrict (ball x₀ (2 * w))ᶜ)) (a : E)
    (ha : ∀ᵐ x ∂μ.restrict (ball x₀ (2 * w))ᶜ, L a x ≠ 0 →
      ‖x - z‖ ≤ Q ∧ P.site (patchMap z b c φ x) = i)
    (hi : latticePoint (r * M)⁻¹ i ∈ Probe.buffer
      (patchImage w r x₀ 0 (patchMap z b c φ)) τ) : a = 0 := by
  apply L.injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [ha, ae_restrict_mem measurableSet_ball.compl,
    Lp.coeFn_zero ℝ 2 (μ.restrict (ball x₀ (2 * w))ᶜ)] with x hx ho he
  rw [he]
  by_contra hn
  exact u.silent h hQ hr (hx hn).1 ho P hm hi (hx hn).2

end RegularStage
end UniqueCFT.Observation.Deformation
end
