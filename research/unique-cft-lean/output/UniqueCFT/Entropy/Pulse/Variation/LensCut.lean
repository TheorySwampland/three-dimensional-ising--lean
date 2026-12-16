module

public import UniqueCFT.Entropy.Pulse.Variation.Lens
import Mathlib.Tactic.Linarith

/-! Exact images of both null cuts. A profile may have affine tails
in the marked frame, so the strict graph inequalities are first
transported and only then restricted to their open interior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Pulse.Short Geometry.Wedge PulseWord Set

variable {R h τ k t : ℝ} {l : Path} {i : Bool} {x c : ℝ}

private def tests (g : Profile) (p : Point) : Prop :=
  ∀ y, spacelike p (profileEdge g y)

private theorem strict_region (g : Profile) :
    region g = interior {p : Point | 0 < p.1 ∧ tests g p} := by
  refine le_antisymm (interior_maximal (fun _ hp => ⟨pos_of_mem hp,region_test hp⟩)
    (isOpen_region g)) (interior_mono ?_)
  rintro p ⟨hp,h⟩
  refine ⟨hp,fun y => ?_⟩
  change g y ≤ p.2.2 + (p.2.1-y)^2 / p.1
  rw [← sub_le_iff_le_add',le_div_iff₀ hp]
  have hy := h y
  simp only [spacelike,profileEdge,sub_zero] at hy
  linarith only [hy]

private theorem strict_opposite (g : Profile) :
    opposite g = interior {p : Point | p.1 < 0 ∧ tests g p} := by
  let u : Point ≃ₜ Point := ⟨⟨reflect,reflect,reflect_twice,reflect_twice⟩,
    continuous_reflect,continuous_reflect⟩
  change u ⁻¹' region (-g) = _
  rw [strict_region,u.preimage_interior]
  apply congrArg interior
  ext p
  change 0 < -p.1 ∧ tests (-g) (reflect p) ↔ p.1 < 0 ∧ tests g p
  rw [neg_pos]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro y
  simpa only [profileEdge,reflect,neg_zero,Pi.neg_apply] using
    reflect_spacelike p (profileEdge g y)

private theorem frontal_tests (ht : 0 < t) (p : Point) (g : Profile) :
    tests g p ↔ tests (focus x c t (backdrop R h τ k l i g))
      (lens R h τ k l i x c t (frontal R i p)) := by
  have eq (y : ℝ) :
      spacelike (lens R h τ k l i x c t (frontal R i p))
        (profileEdge (focus x c t (backdrop R h τ k l i g)) y) ↔
      spacelike p (profileEdge g (y+x+offset R h τ k l i)) := by
    rw [profileEdge,← frontal_edge,lens_spacelike ht,frontal_spacelike]
    rfl
  constructor
  · exact fun h y => (eq y).mpr (h _)
  · intro hz y
    have hi := (eq (y-offset R h τ k l i-x)).mp (hz _)
    rwa [sub_add_cancel,sub_add_cancel] at hi

private theorem through (e : Point ≃ₜ Point) (U V : Set Point)
    (he : ∀ p, p ∈ U ↔ e p ∈ V) : e '' interior U = interior V := by
  rw [show U = e ⁻¹' V from Set.ext he,← e.preimage_interior,e.surjective.image_preimage]

theorem lens_region (R h τ k : ℝ) (l : Path) (i : Bool) (x c : ℝ) (ht : 0 < t)
    (g : Profile) :
    lens R h τ k l i x c t '' (frontal R i '' region g) =
      region (focus x c t (backdrop R h τ k l i g)) := by
  rw [image_image,strict_region,strict_region]
  apply through ((frontal R i).trans (lensEquiv R h τ k l i x c ht))
  intro p
  change _ ∧ _ ↔ 0 < (lens R h τ k l i x c t (frontal R i p)).1 ∧ _
  rw [frontal_normal,div_pos_iff_of_pos_right ht]
  exact and_congr Iff.rfl (frontal_tests ht p g)

theorem lens_opposite (R h τ k : ℝ) (l : Path) (i : Bool) (x c : ℝ) (ht : 0 < t)
    (g : Profile) :
    lens R h τ k l i x c t '' (frontal R i '' opposite g) =
      opposite (focus x c t (backdrop R h τ k l i g)) := by
  rw [image_image,strict_opposite,strict_opposite]
  apply through ((frontal R i).trans (lensEquiv R h τ k l i x c ht))
  intro p
  change _ ∧ _ ↔ (lens R h τ k l i x c t (frontal R i p)).1 < 0 ∧ _
  rw [frontal_normal,div_lt_iff₀ ht,zero_mul]
  exact and_congr Iff.rfl (frontal_tests ht p g)

end UniqueCFT.Entropy.Pulse.Variation
end
