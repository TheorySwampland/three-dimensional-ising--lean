module

public import UniqueCFT.Conformal.Probe.Interpolation.Velocity
public import UniqueCFT.Conformal.Probe.Interpolation.Determinant
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Passing from the convex working chart to a smaller observation
patch. Outside the image of the moving points the extended velocity
vanishes. A fixed buffer around each moving point survives the change
of variables. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe.Interpolation

open Set Metric

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U D : Set X} {f g : X → X} {A B : X → X →L[ℝ] X}
  {H t r : ℝ} {y : X} (P : Interpolation D f g A B H)

include P

theorem restrict (hU : Convex ℝ U) (h : U ⊆ D) : Interpolation U f g A B H :=
  ⟨hU, P.nonneg, fun _ hx => P.first _ (h hx), fun _ hx => P.last _ (h hx),
    fun _ hx => P.first_id _ (h hx), fun _ hx => P.last_id _ (h hx),
    fun _ hx => P.change _ (h hx), fun _ hx => P.displacement _ (h hx)⟩

variable [FiniteDimensional ℝ X]

/-- Equality on the boundary is enough. The derivative bounds need
only hold in a larger convex domain containing the patch closure. -/
theorem edge (hc : closure U ⊆ D) (hf : EqOn f g (frontier U)) : Edge U f g H := by
  intro x hx z hz
  have hU : U ≠ univ := fun h => hz (h.symm ▸ mem_univ z)
  obtain ⟨w, hw, he⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hU
  have h := P.difference (hc (subset_closure hx)) (hc hw.1)
  rw [hf hw, sub_self, sub_zero, ← he] at h
  exact h.trans (mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem hz) P.nonneg)

omit [FiniteDimensional ℝ X] in
theorem moving_preimage (ht : t ∈ Icc (0 : ℝ) 1) (hy : velocity D f g t y ≠ 0) :
    ∃ x ∈ D, g x ≠ f x ∧ line f g x t = y := by
  have hmem : y ∈ (fun z => line f g z t) '' D :=
    by_contra fun h => hy (velocity_outside ht h)
  obtain ⟨x, hx, rfl⟩ := hmem
  rw [P.velocity_at ht hx] at hy
  exact ⟨x, hx, sub_ne_zero.mp hy, rfl⟩

theorem velocity_buffer (hE : Edge D f g H) (hH : H < 1 / 2)
    (ht : t ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r)
    (hb : ∀ x ∈ D, g x ≠ f x → closedBall x r ⊆ D) (hy : velocity D f g t y ≠ 0) :
    closedBall y (r / 2) ⊆ f '' D := by
  obtain ⟨x, hx, hne, rfl⟩ := P.moving_preimage ht hy
  rw [← P.image_eq hE hH ht]
  exact P.covers_ball ht hr (hb x hx hne)

end UniqueCFT.Probe.Interpolation
end
