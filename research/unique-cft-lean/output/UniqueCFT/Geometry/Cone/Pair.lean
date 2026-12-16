module

public import UniqueCFT.Geometry.Cone.TwoEnds
import UniqueCFT.Analysis.Abel.Weight
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral

/-! Evaluation of a rectangular difference in one fixed order. The outer
difference is expanded only after the inner ray integral has been taken.
Each of the four resulting one-dimensional integrals converges absolutely. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Cone

open MeasureTheory UniqueCFT.Abel
open scoped Real

/-- An absolutely convergent whole-line integral with a specified value. -/
def RayIntegral (g : ℝ → ℝ) (v : ℝ) : Prop := Integrable g ∧ (∫ u, g u) = v

theorem RayIntegral.sub {g h : ℝ → ℝ} {v w : ℝ}
    (hg : RayIntegral g v) (hh : RayIntegral h w) :
    RayIntegral (fun u => g u - h u) (v - w) :=
  ⟨hg.1.sub hh.1, by rw [integral_sub hg.1 hh.1, hg.2, hh.2]⟩

/-- Pair the upper-end ray value with the kernel at the lower endpoint. -/
theorem right_pair (f : ℝ → ℝ) {x y : ℝ} (h : x < y) :
    RayIntegral (fun r => kernel (x - r) * rayValue f y (y - r))
      (-2 * π * (f y / (y - x))) := by
  have hd := sub_pos.mpr h
  obtain ⟨hi, he⟩ := kernel_weight_integral hd
  let g (u : ℝ) := kernel u / ((y - x + u) * Real.sqrt (y - x + u))
  have eq : (fun r => kernel (x - r) * rayValue f y (y - r)) =
      fun r => (-π * f y) * g (x - r) := by
    funext r
    unfold rayValue g
    rw [show y - x + (x - r) = y - r by ring]
    ring
  rw [eq]
  refine ⟨(hi.comp_sub_left x).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_left_eq_self]
  unfold g
  rw [he]
  ring

/-- Pair the lower-end ray value with the kernel at the upper endpoint. -/
theorem left_pair (f : ℝ → ℝ) {x y : ℝ} (h : x < y) :
    RayIntegral (fun z => kernel (z - y) * rayValue f x (z - x))
      (-2 * π * (f x / (y - x))) := by
  have hd := sub_pos.mpr h
  obtain ⟨hi, he⟩ := kernel_weight_integral hd
  let g (u : ℝ) := kernel u / ((y - x + u) * Real.sqrt (y - x + u))
  have eq : (fun z => kernel (z - y) * rayValue f x (z - x)) =
      fun z => (-π * f x) * g (z - y) := by
    funext z
    unfold rayValue g
    rw [show y - x + (z - y) = z - x by ring]
    ring
  rw [eq]
  refine ⟨(hi.comp_sub_right y).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self]
  unfold g
  rw [he]
  ring

/-- Shared algebra of the two integration orders. A ray formula is only
needed where the outer kernel difference is supported. -/
theorem pair_difference (H : ℝ → ℝ → ℝ) (K₀ K₁ J₀ J₁ D₀ D₁ : ℝ → ℝ)
    {v₀₀ v₀₁ v₁₀ v₁₁ : ℝ}
    (h₀ : ∀ r, K₁ r - K₀ r ≠ 0 → RayIntegral (fun z => H r z * J₀ z) (D₀ r))
    (h₁ : ∀ r, K₁ r - K₀ r ≠ 0 → RayIntegral (fun z => H r z * J₁ z) (D₁ r))
    (h₀₀ : RayIntegral (fun r => K₀ r * D₀ r) v₀₀)
    (h₀₁ : RayIntegral (fun r => K₀ r * D₁ r) v₀₁)
    (h₁₀ : RayIntegral (fun r => K₁ r * D₀ r) v₁₀)
    (h₁₁ : RayIntegral (fun r => K₁ r * D₁ r) v₁₁) :
    (∫ r, ∫ z, (K₁ r - K₀ r) * (J₁ z - J₀ z) * H r z) =
      (v₁₁ - v₁₀) - (v₀₁ - v₀₀) := by
  refine Eq.trans ?_ (((h₁₁.sub h₁₀).sub (h₀₁.sub h₀₀)).2)
  apply integral_congr_ae
  filter_upwards with r
  rw [show (fun z => (K₁ r - K₀ r) * (J₁ z - J₀ z) * H r z) =
      fun z => (K₁ r - K₀ r) * (H r z * J₁ z - H r z * J₀ z) by funext; ring,
    integral_const_mul]
  by_cases h : K₁ r - K₀ r = 0
  · rw [sub_eq_zero.mp h]
    ring
  · rw [((h₁ r h).sub (h₀ r h)).2]
    ring

end UniqueCFT.Geometry.Cone
end
