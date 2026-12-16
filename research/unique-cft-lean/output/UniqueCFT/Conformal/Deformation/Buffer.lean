module

public import UniqueCFT.Conformal.Deformation.Rescale
public import UniqueCFT.Conformal.Probe.Interpolation.Patch

/-! A supported change of accumulated cutoffs. We permit the unit of
length r to be larger than the actual cutoff radius w, as is useful for
patches on which the dose must be small in the rescaled coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open QFTInfra.Foundation Metric Set

/-- The chart has twice the radius of the patch, which in turn has
twice the radius of the support of the change. -/
def patchDomain (w r : ℝ) : Set (Point 2) := closedBall 0 (4 * w / r)
def patchRegion (w r : ℝ) : Set (Point 2) := ball 0 (2 * w / r)

/-- A pair of cutoffs with one locally supported difference.
Smoothness and derivative bounds are only required in the working box. -/
structure PatchStep (R w B : ℝ) (z b c x₀ : Point 2) (φ ψ : Point 2 → ℝ) : Prop where
  scale : PatchScale R w B b c
  domain : ∀ x, ‖x - x₀‖ ≤ 4 * w → ‖x - z‖ ≤ R
  first : ∀ x, ‖x - x₀‖ ≤ 4 * w → CutoffAt w B φ x
  last : ∀ x, ‖x - x₀‖ ≤ 4 * w → CutoffAt w B ψ x
  measurable_first : Measurable φ
  measurable_last : Measurable ψ
  support : ∀ x, w ≤ ‖x - x₀‖ → φ x = ψ x
  small : 300 * R * ‖b‖ + patchCost R w B b c < 1 / 2

variable {R w r B Δ : ℝ} {b c z x x₀ y₀ : Point 2} {φ ψ : Point 2 → ℝ}

theorem patch_inside (hw : 0 < w) (hr : w ≤ r) : closure (patchRegion w r) ⊆ patchDomain w r := by
  have hr' := hw.trans_le hr
  exact closure_ball_subset_closedBall.trans (closedBall_subset_closedBall
    (div_le_div_of_nonneg_right (by linarith : 2 * w ≤ 4 * w) hr'.le))

theorem norm_from_scaled (hr : 0 < r) (x₀ x : Point 2) :
    ‖x₀ + r • x - x₀‖ = r * ‖x‖ := by
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]

theorem patchDomain_radius (hr : 0 < r) (hx : x ∈ patchDomain w r) (x₀ : Point 2) :
    ‖x₀ + r • x - x₀‖ ≤ 4 * w := by
  rw [norm_from_scaled hr, ← le_div_iff₀' hr]
  simpa only [patchDomain, mem_closedBall, dist_zero_right] using hx

theorem patchRegion_notMem (hw : 0 < w) (hr : w ≤ r) (hx : x ∉ patchRegion w r) :
    w / r ≤ ‖x‖ := by
  rw [patchRegion, mem_ball, dist_zero_right, not_lt] at hx
  exact (div_le_div_of_nonneg_right (by linarith : w ≤ 2 * w) (hw.le.trans hr)).trans hx

namespace PatchStep

variable (h : PatchStep R w B z b c x₀ φ ψ)
include h

theorem cost_lt : patchCost R w B b c < 1 / 2 :=
  (le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) h.scale.radius_pos.le)
    (norm_nonneg b))).trans_lt h.small

theorem same (hr : w ≤ r) (hx : w / r ≤ ‖x‖) :
    φ (x₀ + r • x) = ψ (x₀ + r • x) := by
  have hr' := h.scale.width.trans_le hr
  apply h.support
  rw [norm_from_scaled hr']
  exact (div_le_iff₀' hr').mp hx

theorem map_eq (hr : w ≤ r) (hx : w / r ≤ ‖x‖) (y₀ : Point 2) :
    scaledMap r x₀ y₀ (patchMap z b c φ) x = scaledMap r x₀ y₀ (patchMap z b c ψ) x := by
  simp only [scaledMap, patchMap, h.same hr hx]

theorem weight_eq (hr : w ≤ r) (hx : w / r ≤ ‖x‖) (Δ : ℝ) :
    scaledWeight r x₀ (patchWeight Δ z b c φ) x =
      scaledWeight r x₀ (patchWeight Δ z b c ψ) x := by
  simp only [scaledWeight, patchWeight, h.same hr hx]

theorem boundary (hr : w ≤ r) (y₀ : Point 2) :
    EqOn (scaledMap r x₀ y₀ (patchMap z b c φ))
      (scaledMap r x₀ y₀ (patchMap z b c ψ)) (frontier (patchRegion w r)) := by
  intro x hx
  have he : x ∉ patchRegion w r := by
    have ho : IsOpen (patchRegion w r) := isOpen_ball
    exact fun hx' => hx.2 (ho.interior_eq.symm ▸ hx')
  exact h.map_eq hr (patchRegion_notMem h.scale.width hr he) y₀

/-- Every point that moves has a whole ball of the original cutoff
radius around it in the open patch, in the selected units. -/
theorem buffer (hr : w ≤ r) (y₀ : Point 2) (x : Point 2) (_ : x ∈ patchRegion w r)
    (hne : scaledMap r x₀ y₀ (patchMap z b c ψ) x ≠ scaledMap r x₀ y₀ (patchMap z b c φ) x) :
    closedBall x (w / r) ⊆ patchRegion w r := by
  have hx : ‖x‖ < w / r := lt_of_not_ge fun he => hne (h.map_eq hr he y₀).symm
  intro y hy
  rw [patchRegion, mem_ball, dist_zero_right]
  have ht := norm_le_norm_sub_add y x
  rw [mem_closedBall, dist_eq_norm] at hy
  rw [show 2 * w / r = w / r + w / r by ring]
  exact ht.trans_lt (add_lt_add_of_le_of_lt hy hx)

theorem interpolation (hr : w ≤ r) (y₀ : Point 2) :
    Probe.Interpolation (patchDomain w r)
      (scaledMap r x₀ y₀ (patchMap z b c φ)) (scaledMap r x₀ y₀ (patchMap z b c ψ))
      (fun y => fderiv ℝ (patchMap z b c φ) (x₀ + r • y))
      (fun y => fderiv ℝ (patchMap z b c ψ) (x₀ + r • y)) (patchCost R w B b c) := by
  have hr' := h.scale.width.trans_le hr
  have hp (x) (hx : x ∈ patchDomain w r) := patchDomain_radius hr' hx x₀
  have hd (x) (hx : x ∈ patchDomain w r) := h.domain _ (hp x hx)
  have hf (x) (hx : x ∈ patchDomain w r) := h.first _ (hp x hx)
  have hg (x) (hx : x ∈ patchDomain w r) := h.last _ (hp x hx)
  refine ⟨convex_closedBall _ _, h.scale.cost_nonneg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x hx => scaledMap_hasFDerivAt hr'
      ((patchMap_contDiffAt h.scale (hd x hx) (hf x hx)).differentiableAt one_ne_zero) y₀
  · exact fun x hx => scaledMap_hasFDerivAt hr'
      ((patchMap_contDiffAt h.scale (hd x hx) (hg x hx)).differentiableAt one_ne_zero) y₀
  · exact fun x hx => (patchMap_fderiv_id_le h.scale (hd x hx) (hf x hx)).trans h.small.le
  · exact fun x hx => (patchMap_fderiv_id_le h.scale (hd x hx) (hg x hx)).trans h.small.le
  · exact fun x hx => patchMap_fderiv_sub_le h.scale (hd x hx) (hg x hx) (hf x hx)
  · intro x hx
    rw [scaledMap_sub hr']
    exact (div_le_div_of_nonneg_right
      (patchMap_sub_le h.scale (hd x hx) (hg x hx) (hf x hx)) hr'.le).trans
      ((div_le_div_of_nonneg_left (by positivity) h.scale.width hr).trans h.scale.displacement_le)

/-- All data needed by the straight-path change-of-variables theorem. -/
theorem patch (hr : w ≤ r) (y₀ : Point 2) :
    Probe.Patch (patchDomain w r) (patchRegion w r)
      (scaledMap r x₀ y₀ (patchMap z b c φ)) (scaledMap r x₀ y₀ (patchMap z b c ψ))
      (fun y => fderiv ℝ (patchMap z b c φ) (x₀ + r • y))
      (fun y => fderiv ℝ (patchMap z b c ψ) (x₀ + r • y)) (patchCost R w B b c) :=
  ⟨h.interpolation hr y₀, scaledMap_measurable _ _ _ (patchMap_measurable _ _ _ h.measurable_first),
    scaledMap_measurable _ _ _ (patchMap_measurable _ _ _ h.measurable_last),
    convex_ball _ _, isOpen_ball, patch_inside h.scale.width hr,
    h.boundary hr y₀, h.cost_lt⟩

end PatchStep
end UniqueCFT.Observation.Deformation
end
