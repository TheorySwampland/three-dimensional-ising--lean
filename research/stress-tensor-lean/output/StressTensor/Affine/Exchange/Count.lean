module

public import StressTensor.Affine.Exchange.Bounds

/-! Normalized counting of rows and columns on the observation domain.
The bounds are uniform over the offset and both detector strengths. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open QFTModel.Ising3D
open UniqueCFT.Report.Seam (radius_mul)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {R : ℝ} {s t : ℕ} {y : Site}

theorem Mode.density_nonneg (m : Mode) (s : ℕ) : 0 ≤ m.density s := by
  cases m <;> simp only [density] <;> positivity

theorem Widths.relative (h : Widths R s t) (m : Mode) :
    m.density s * m.mass t ≤ 27 := by
  cases m
  · simp only [Mode.density, Mode.mass]
    rw [← div_eq_inv_mul, div_le_iff₀ (by have := h.odd.pos; positivity)]
    have ht : (t:ℝ) ≤ 3*(s:ℝ) := by exact_mod_cast h.comparable
    exact (pow_le_pow_left₀ (by positivity) ht 3).trans_eq (by ring)
  norm_num [Mode.density, Mode.mass]

theorem Widths.columns (h : Widths R s t) :
    ((t:ℝ)^3)⁻¹ * ((footprint (outerBox R) t).card : ℝ) ≤ 27 * (R/t)^3 := by
  have hr := h.pos
  have hh : footprint (outerBox R) t ⊆ box ⌊R⌋₊ := by
    intro y hy
    exact mem_of_radius ((radius_of_mem (by positivity)
      (footprint_inside hr h.odd'.pos h.small' hy)).trans (by linarith))
  have hu := (Nat.cast_le.mpr (Finset.card_le_card hh)).trans (box_count (by linarith [h.radius]))
  exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ ((t:ℝ)^3)⁻¹)).trans_eq (by
    rw [div_pow, div_eq_mul_inv]; ring)

theorem Widths.rows_count (h : Widths R s t) (m : Mode)
    (hy : y ∈ footprint (outerBox R) t) :
    m.density s * ((m.rows (outerBox R) s t y).card:ℝ) ≤ 729 * (R/t)^3 := by
  have ht := h.odd'.pos
  have hp : 0 < (m.step t:ℝ) := by exact_mod_cast m.step_pos ht
  have hr := h.pos
  have hj : 1 ≤ R/m.step t := by
    rw [le_div_iff₀ hp, one_mul]
    cases m
    · simp only [Mode.step, Nat.cast_one]
      linarith [h.radius]
    exact h.small'.trans (by linarith)
  have hh : m.rows (outerBox R) s t y ⊆
      (box ⌊R/m.step t⌋₊).image (fun i => m.step t • i + y) := by
    intro x hx
    obtain ⟨i,he⟩ := rows_divisible m hx
    refine Finset.mem_image.mpr ⟨i, mem_of_radius ?_, by rw [he, sub_add_cancel]⟩
    have hx' := radius_of_mem (by positivity) (h.rows_inside m hy hx)
    have hy' := radius_of_mem (by positivity) (footprint_inside hr ht h.small' hy)
    have hl : (latticeRadius (x-y):ℝ) ≤ R := by linarith only [hx', hy', triangle_origin x y, hr]
    rw [← he, radius_mul, Nat.cast_mul] at hl
    exact (le_div_iff₀' hp).mpr hl
  have hu := (Nat.cast_le.mpr ((Finset.card_le_card hh).trans Finset.card_image_le)).trans
    (box_count hj)
  calc
    _ ≤ m.density s * (27*(R/m.step t)^3) :=
      mul_le_mul_of_nonneg_left hu (m.density_nonneg s)
    _ = 27 * (m.density s * m.mass t) * (R/t)^3 := by
      cases m <;> simp only [Mode.step, Mode.mass, Nat.cast_one, div_one] <;> field_simp
    _ ≤ 27 * 27 * (R/t)^3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.relative m) (by norm_num))
        (by positivity)
    _ = _ := by ring

end StressTensor.Affine.Exchange
end
