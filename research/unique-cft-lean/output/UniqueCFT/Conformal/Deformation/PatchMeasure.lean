module

public import UniqueCFT.Conformal.Deformation.Buffer
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Size and location of a scaled observation patch. The reference
translation of its image is arbitrary and the estimates are independent
of that choice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open QFTInfra.Foundation MeasureTheory Metric Set

variable {R w r B Δ : ℝ} {b c z x x₀ : Point 2} {φ ψ : Point 2 → ℝ}

theorem measurableSet_patchRegion (w r : ℝ) : MeasurableSet (patchRegion w r) := measurableSet_ball
theorem measurableSet_patchDomain (w r : ℝ) : MeasurableSet (patchDomain w r) := measurableSet_closedBall

instance (w r : ℝ) : IsFiniteMeasure (volume.restrict (patchRegion w r)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

instance (w r : ℝ) : IsFiniteMeasure (volume.restrict (patchDomain w r)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩

theorem patchRegion_volume (hw : 0 < w) (hr : w ≤ r) :
    volume (patchRegion w r) = ENNReal.ofReal ((4 * w / r) ^ 3) := by
  have hr' := hw.trans_le hr
  rw [patchRegion, Real.volume_pi_ball _ (by positivity), show 2 * (2 * w / r) = 4 * w / r by ring]
  rfl

theorem patchDomain_volume (hw : 0 < w) (hr : w ≤ r) :
    volume (patchDomain w r) = ENNReal.ofReal ((8 * w / r) ^ 3) := by
  have hr' := hw.trans_le hr
  rw [patchDomain, Real.volume_pi_closedBall _ (by positivity),
    show 2 * (4 * w / r) = 8 * w / r by ring]
  rfl

namespace PatchStep

variable (h : PatchStep R w B z b c x₀ φ ψ)
include h

/-- In the common scaled coordinates the image lies in a ball of at most
twice the radius, centered at the image of the origin. -/
theorem image_subset (hr : w ≤ r) (y₀ : Point 2) :
    (scaledMap r x₀ y₀ (patchMap z b c φ)) '' patchRegion w r ⊆
      ball (scaledMap r x₀ y₀ (patchMap z b c φ) 0) (4 * w / r) := by
  have hw := h.scale.width
  have hr' := hw.trans_le hr
  have h0 : (0 : Point 2) ∈ patchRegion w r := mem_ball_self (by positivity)
  rintro _ ⟨x, hx, rfl⟩
  have ht := (h.patch hr y₀).inner.upper (left_mem_Icc.mpr zero_le_one) hx h0
  simp only [Probe.line_zero] at ht
  apply mem_ball.mpr
  exact ht.trans_lt ((mul_lt_mul_of_pos_left (mem_ball.mp hx)
    (by norm_num : (0 : ℝ) < 2)).trans_eq (by ring))

theorem image_volume_le (hr : w ≤ r) (y₀ : Point 2) :
    volume ((scaledMap r x₀ y₀ (patchMap z b c φ)) '' patchRegion w r) ≤
      ENNReal.ofReal ((8 * w / r) ^ 3) := by
  have hw := h.scale.width
  have hr' := hw.trans_le hr
  apply (measure_mono (h.image_subset hr y₀)).trans_eq
  rw [Real.volume_pi_ball _ (by positivity), show 2 * (4 * w / r) = 8 * w / r by ring]
  rfl

/-- When the output translation is the physical image of the center,
the reported points all lie within 4w/r of the origin. -/
theorem centered_image (hr : w ≤ r) :
    (scaledMap r x₀ (patchMap z b c φ x₀) (patchMap z b c φ)) '' patchRegion w r ⊆
      ball 0 (4 * w / r) := by
  simpa only [show scaledMap r x₀ (patchMap z b c φ x₀) (patchMap z b c φ) 0 = 0 by
    simp [scaledMap]] using h.image_subset hr (patchMap z b c φ x₀)

theorem weights (hr : w ≤ r) (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1) (hx : x ∈ patchDomain w r) :
    |scaledWeight r x₀ (patchWeight Δ z b c φ) x| ≤ 2 ∧
    |scaledWeight r x₀ (patchWeight Δ z b c ψ) x| ≤ 2 ∧
    |scaledWeight r x₀ (patchWeight Δ z b c φ) x -
      scaledWeight r x₀ (patchWeight Δ z b c ψ) x| ≤ patchCost R w B b c := by
  have hd := patchDomain_radius (h.scale.width.trans_le hr) hx x₀
  have h₁ := patchWeight_range h.scale (h.domain _ hd) (h.first _ hd) hlo hhi
  have h₂ := patchWeight_range h.scale (h.domain _ hd) (h.last _ hd) hlo hhi
  refine ⟨(abs_of_pos h₁.1).le.trans h₁.2, (abs_of_pos h₂.1).le.trans h₂.2, ?_⟩
  have hl := patchWeight_sub_le h.scale (h.domain _ hd) (h.first _ hd) (h.last _ hd) hlo hhi
  apply hl.trans
  have he := mul_le_mul_of_nonneg_right h.scale.rate_le (norm_nonneg (b - c))
  have hn := mul_nonneg h.scale.radius_pos.le (norm_nonneg (b - c))
  simp only [patchCost, div_eq_mul_inv] at he ⊢
  linarith only [hn, he]

theorem weights_ae (hr : w ≤ r) (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1) :
    ∀ᵐ x ∂volume.restrict (patchRegion w r),
      |scaledWeight r x₀ (patchWeight Δ z b c φ) x| ≤ 2 ∧
      |scaledWeight r x₀ (patchWeight Δ z b c ψ) x| ≤ 2 ∧
      |scaledWeight r x₀ (patchWeight Δ z b c φ) x -
        scaledWeight r x₀ (patchWeight Δ z b c ψ) x| ≤ patchCost R w B b c := by
  filter_upwards [ae_restrict_mem (measurableSet_patchRegion _ _)] with x hx
  exact h.weights hr hlo hhi (patch_inside h.scale.width hr (subset_closure hx))

end PatchStep
end UniqueCFT.Observation.Deformation
end
