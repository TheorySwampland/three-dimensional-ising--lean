module

public import UniqueCFT.Lattice.Strip.Window.Correction
public import UniqueCFT.Entropy.Kosaki.GermPrediction

/-! The two-sided density correction formula for an actual finite
resampling operator on the coupled probability space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki Transfer

namespace Update

variable {A B W U I R : Type*} [Fintype A] [Fintype B]
    {T : A → B → ℝ} {v : FiberSpace W U} (e : W ≃ I × R) (p : R → I → ℝ)
    (C : VacuumChart T v) {α : Type*} [MeasurableSpace α] {μ : Measure α} (D : Draw μ T)
    [MeasurableSpace R] [MeasurableSpace U]

theorem measurable_retained :
    Measurable (fun ω => retained e C (D.left ω) (D.right ω)) := by
  classical
  intro s _
  let F (a : A) (b : B) := if retained e C a b ∈ s then (1 : ℝ) else 0
  have he : (fun ω => retained e C (D.left ω) (D.right ω)) ⁻¹' s =
      (fun ω => F (D.left ω) (D.right ω)) ⁻¹' {1} := by
    ext ω
    simp [F]
  rw [he]
  exact D.measurable F (measurableSet_singleton _)

variable [Fintype U] [Fintype R] [MeasurableSingletonClass R] [MeasurableSingletonClass U]
    [IsFiniteMeasure μ]

abbrev retainedSpace := recordSpace μ (measurable_retained e C D)

variable [Fintype I] [Nonempty I]

theorem predict_lift (f : A → B → ℝ) :
    (retainedSpace e C D).starProjection (D.lift (fun a b => correction e p C a b * f a b)) =
      recordMap μ (measurable_retained e C D) (prediction e p C f) := by
  apply record_projection_eq_of_pair
  intro g
  refine Eq.trans ?_ (prediction_pair e p C D f g)
  apply integral_congr_ae
  filter_upwards [D.lift_ae (fun a b => correction e p C a b * f a b)] with ω hω
  rw [hω]

theorem resample_lift [Fintype W] [DecidableEq W] [DecidableEq R]
    (hp : ∀ d i, 0 ≤ p d i) (hs : ∀ d, ∑ i, p d i = 1) (f : A → B → ℝ) :
    D.lift (scalar C (conditional e p).matrix f) =ᵐ[μ]
      fun ω => correction e p C (D.left ω) (D.right ω) *
        (retainedSpace e C D).starProjection
          (D.lift (fun a b => correction e p C a b * f a b)) ω := by
  rw [predict_lift]
  filter_upwards [D.lift_ae (scalar C (conditional e p).matrix f),
    recordMap_ae μ (measurable_retained e C D) (prediction e p C f)] with ω h₁ h₂
  rw [h₁, h₂]
  exact scalar_eq_correction e p C hp hs f _ _

end Update

end UniqueCFT.StripWindow
end
