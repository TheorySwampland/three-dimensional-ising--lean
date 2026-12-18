module

public import StressTensor.Affine.Norm.Spread.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Distance, support and volume of the scattered cells. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Spread

open MeasureTheory QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable {D : Finset Site} {s : ℕ}

theorem measurable_region (D : Finset Site) (s : ℕ) : MeasurableSet (region D s) := by
  have he : region D s = ⋃ i ∈ D, tile s i := by ext; simp [region]
  rw [he]
  exact D.measurableSet_biUnion fun _ _ => Metric.isClosed_closedBall.measurableSet

/-- Rounding a point in each cell changes distances by at most one
quarter step, uniformly at the boundary of the report. -/
theorem distance (hs : 0 < s) (x y : Space D s) :
    dist x y * s ≤ (latticeRadius (site D s y - site D s x) : ℝ) + 1/4 ∧
    (latticeRadius (site D s y - site D s x) : ℝ) ≤ dist x y * s + 1/4 := by
  have h₁ := mul_le_mul_of_nonneg_right
    (dist_triangle4_right x.val y.val (center s (site D s x)) (center s (site D s y)))
    (scale_pos s).le
  have h₂ := mul_le_mul_of_nonneg_right
    (dist_triangle4_left x.val y.val (center s (site D s x)) (center s (site D s y)))
    (scale_pos s).le
  simp only [add_mul, center_distance] at h₁ h₂
  rw [← scale_eq hs]
  change dist x.val y.val * _ ≤ _ ∧ _ ≤ dist x.val y.val * _ + _
  constructor <;> linarith only [h₁, h₂, tile_distance (mem_tile x), tile_distance (mem_tile y)]

theorem precise (hs : 0 < s) (x y : Space D s) :
    (latticeRadius (site D s y - site D s x) : ℝ) ≤ 2 * dist x y * s := by
  by_cases h : site D s y = site D s x
  · rw [h, sub_self, latticeRadius_eq_zero.mpr rfl, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg zero_le_two dist_nonneg) (Nat.cast_nonneg _)
  have hl : 1 ≤ (latticeRadius (site D s y - site D s x) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (fun hz => h (sub_eq_zero.mp (latticeRadius_eq_zero.mp hz)))
  linarith only [hl, (distance hs x y).2]

theorem support {l : ℝ} (hs : 0 < s) (hl : 1 ≤ l*s) {o : Site} (x : Space D s)
    (hx : (latticeRadius (site D s x - o) : ℝ) ≤ l*s) :
    x.val ∈ Metric.closedBall (center s o) (2*l) := by
  have he := mul_le_mul_of_nonneg_right
    (dist_triangle_right x.val (center s o) (center s (site D s x))) (scale_pos s).le
  rw [add_mul, center_distance] at he
  rw [Metric.mem_closedBall, ← mul_le_mul_iff_left₀ (scale_pos s)]
  rw [← scale_eq hs] at hl hx
  linarith only [he, tile_distance (mem_tile x), hl, hx]

def base (D : Finset Site) (s : ℕ) : Measure (Space D s) :=
  (volume : Measure (Point 2)).comap Subtype.val

theorem base_apply (A : Set (Space D s)) :
    base D s A = volume (Subtype.val '' A : Set (Point 2)) :=
  comap_subtypeVal_apply (measurable_region D s) volume A

theorem base_fiber {i : Site} (hi : i ∈ D) :
    base D s {x | site D s x = i} = ENNReal.ofReal ((2 * (1 / (8 * scale s))) ^ 3) := by
  have he : Subtype.val '' {x | site D s x = i} = tile s i := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (site_eq z i).mp hz
    · intro hx
      exact ⟨⟨x, i, hi, hx⟩, (site_eq _ i).mpr hx, rfl⟩
  rw [base_apply, he, tile, Real.volume_pi_closedBall _ (by have := scale_pos s; positivity),
    Fintype.card_fin]

end StressTensor.Affine.Spread
end
