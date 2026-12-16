module

public import UniqueCFT.Conformal.Deformation.PatchMeasure
public import UniqueCFT.Lattice.Even.Integral

/-! The image measure and its support in the coordinates of the
microscopic collision estimates. Its diameter is controlled independently
of the chosen output translation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open QFTInfra.Foundation MeasureTheory Metric Set Sampling

/-- Lebesgue measure on the common image at the two endpoints. -/
def patchImage (w r : ℝ) (x₀ y₀ : Point 2) (f : Point 2 → Point 2) : Set (Point 2) :=
  scaledMap r x₀ y₀ f '' patchRegion w r

variable {R w r B L : ℝ} {b c z x₀ : Point 2} {φ ψ : Point 2 → ℝ}

namespace PatchStep

variable (h : PatchStep R w B z b c x₀ φ ψ)
include h

theorem image_open (hr : w ≤ r) (y₀ : Point 2) :
    IsOpen (patchImage w r x₀ y₀ (patchMap z b c φ)) :=
  (h.patch hr y₀).open_image

theorem finite_image (hr : w ≤ r) (y₀ : Point 2) :
    IsFiniteMeasure (volume.restrict (patchImage w r x₀ y₀ (patchMap z b c φ))) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact (h.image_volume_le hr y₀).trans_lt ENNReal.ofReal_lt_top

theorem image_ae (hr : w ≤ r) (y₀ : Point 2) :
    ∀ᵐ x ∂volume.restrict (patchImage w r x₀ y₀ (patchMap z b c φ)),
      x ∈ patchImage w r x₀ y₀ (patchMap z b c φ) :=
  ae_restrict_mem (h.image_open hr y₀).measurableSet

theorem image_measure_le (hr : w ≤ r) (y₀ : Point 2) :
    volume.restrict (patchImage w r x₀ y₀ (patchMap z b c φ)) ≤
      localVolume (‖scaledMap r x₀ y₀ (patchMap z b c φ) 0‖ + 4 * w / r) := by
  apply Measure.restrict_mono _ le_rfl
  intro x hx
  have hd := mem_ball.mp (h.image_subset hr y₀ hx)
  rw [dist_eq_norm] at hd
  rw [mem_closedBall, dist_zero_right, add_comm _ (4 * w / r)]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add_left hd.le _)

theorem centered_image_measure_le (hr : w ≤ r) :
    volume.restrict (patchImage w r x₀ (patchMap z b c φ x₀) (patchMap z b c φ)) ≤
      localVolume 4 := by
  have hr' := h.scale.width.trans_le hr
  have ht : 4 * w / r ≤ 4 := (div_le_iff₀ hr').mpr (by gcongr)
  exact Measure.restrict_mono ((h.centered_image hr).trans
    (ball_subset_closedBall.trans (closedBall_subset_closedBall ht))) le_rfl

theorem image_diameter (hr : w ≤ r) (y₀ : Point 2) (hL : 8 ≤ L) {x y : Point 2}
    (hx : x ∈ patchImage w r x₀ y₀ (patchMap z b c φ))
    (hy : y ∈ patchImage w r x₀ y₀ (patchMap z b c φ)) :
    ‖y - x‖ ≤ L * (w / r) := by
  have hx' := mem_ball.mp (h.image_subset hr y₀ hx)
  have hy' := mem_ball.mp (h.image_subset hr y₀ hy)
  have hw := h.scale.width
  have hr' := hw.trans_le hr
  rw [← dist_eq_norm]
  apply (dist_triangle_right y x (scaledMap r x₀ y₀ (patchMap z b c φ) 0)).trans
  apply (add_le_add hy'.le hx'.le).trans
  rw [show 4 * w / r + 4 * w / r = 8 * (w / r) by ring]
  exact mul_le_mul_of_nonneg_right hL (by positivity)

theorem image_diameter_ae (hr : w ≤ r) (y₀ : Point 2) (hL : 8 ≤ L) :
    let μ := volume.restrict (patchImage w r x₀ y₀ (patchMap z b c φ))
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ‖y - x‖ ≤ L * (w / r) :=
  (h.image_ae hr y₀).mono fun _ hx =>
    (h.image_ae hr y₀).mono fun _ hy => h.image_diameter hr y₀ hL hx hy

end PatchStep
end UniqueCFT.Observation.Deformation
end
