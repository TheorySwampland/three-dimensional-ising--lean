module

public import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Tactic.Abel

/-! A continuous function holomorphic off one horizontal line is
holomorphic across that line. Split only the rectangles meeting the
line, then use Morera's theorem in its rectangular form. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex Set MeasureTheory
open scoped Interval

variable {U : Set ℂ} {f : ℂ → ℂ} {a : ℝ}

private theorem line_not_between (u v : ℝ) :
    u ∉ Ioo (min u v) (max u v) ∧ v ∉ Ioo (min u v) (max u v) := by
  rcases le_total u v with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h]

/-- Removal of a horizontal seam, local on any open set. -/
theorem differentiableOn_of_horizontal (ho : IsOpen U) (hc : ContinuousOn f U)
    (hd : ∀ z ∈ U, z.im ≠ a → DifferentiableAt ℂ f z) :
    DifferentiableOn ℂ f U := by
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn ho).mp ⟨?_, hc⟩
  intro z w hrect
  apply eq_neg_of_add_eq_zero_left
  rw [wedgeIntegral_add_wedgeIntegral_eq]
  have part (u v : ℝ) (h : [[u, v]] ⊆ [[z.im, w.im]])
      (ha : a ∉ Ioo (min u v) (max u v)) :
      (∫ x : ℝ in z.re..w.re, f (x + u * I)) - (∫ x : ℝ in z.re..w.re, f (x + v * I)) +
        I • (∫ y : ℝ in u..v, f (w.re + y * I)) -
        I • (∫ y : ℝ in u..v, f (z.re + y * I)) = 0 := by
    have hs : [[z.re, w.re]] ×ℂ [[u, v]] ⊆ U :=
      fun _ hx => hrect ⟨hx.1, h hx.2⟩
    refine integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f
      ⟨z.re, u⟩ ⟨w.re, v⟩ (hc.mono hs) ?_
    intro x hx
    exact (hd x (hs ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩)
      (fun he => ha (he ▸ hx.2))).differentiableWithinAt
  by_cases ha : a ∈ [[z.im, w.im]]
  · have h₁ := uIcc_subset_uIcc_left ha
    have h₂ := uIcc_subset_uIcc_right ha
    have lo := part _ _ h₁ (line_not_between _ _).2
    have hi := part _ _ h₂ (line_not_between _ _).1
    have hsplit (r : ℝ) (hr : r ∈ [[z.re, w.re]]) :
        (∫ y : ℝ in z.im..a, f (r + y * I)) + (∫ y : ℝ in a..w.im, f (r + y * I)) =
          (∫ y : ℝ in z.im..w.im, f (r + y * I)) := by
      have hm : ContinuousOn (fun y : ℝ => f (r + y * I)) [[z.im, w.im]] := by
        refine hc.comp (continuousOn_const.add
          (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)) ?_
        intro y hy
        apply hrect
        change (r : ℂ) + y * I ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]]
        simpa [mem_reProdIm] using And.intro hr hy
      exact intervalIntegral.integral_add_adjacent_intervals
        ((hm.mono h₁).intervalIntegrable) ((hm.mono h₂).intervalIntegrable)
    rw [← hsplit _ right_mem_uIcc, ← hsplit _ left_mem_uIcc, smul_add, smul_add]
    exact (show _ = _ + _ by abel).trans ((congrArg₂ (· + ·) lo hi).trans (add_zero _))
  · exact part _ _ (Subset.refl _) (fun h => ha (Ioo_subset_Icc_self h))

end UniqueCFT.Modular
end
