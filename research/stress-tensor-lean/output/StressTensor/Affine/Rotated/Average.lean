module

public import StressTensor.Affine.Rotated.Full
public import StressTensor.Affine.Exchange.Aggregate

/-! The rotated row footprint and the axial column footprint have the
same normalized volume estimate. The summands may be signed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated.Frame

open QFTModel.Ising3D Exchange

variable {s : ℕ} (f : Rotated.Frame s) {R a b : ℝ}

theorem row_count (h : Widths R s s) :
    ((s:ℝ)^3)⁻¹ * ((f.footprint (outerBox R)).card:ℝ) ≤ 27 * (R/s)^3 := by
  have hr := h.pos
  have hu : f.footprint (outerBox R) ⊆ box ⌊R⌋₊ :=
    fun _ hx => mem_of_radius ((radius_of_mem (by positivity) (f.footprint_inside h hx)).trans
      (by linarith))
  have hv := (Nat.cast_le.mpr (Finset.card_le_card hu)).trans (box_count (by linarith [h.radius]))
  exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ ((s:ℝ)^3)⁻¹)).trans_eq (by
    rw [div_pow, div_eq_mul_inv]; ring)

theorem average_le (h : Widths R s s) {F H : Site → Site → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : ∀ y, |∑ x ∈ f.footprint (outerBox R), H x y| ≤ a * (s:ℝ)^3)
    (he : ∀ y ∈ Exchange.footprint (outerBox R) s, ∀ x ∈ f.footprint (outerBox R),
      |F x y - H x y| ≤ b) :
    |f.average (outerBox R) F| ≤ 27*(R/s)^3 * (a + 27*(R/s)^3*b) := by
  have hr := h.pos
  have hs : (s:ℝ) ≠ 0 := by have := h.odd.pos; positivity
  have hp : 0 ≤ ((s:ℝ)^3)⁻¹ := by positivity
  refine weighted_sum hp (by positivity) h.columns ?_
  intro y hy
  have h₁ : |((s:ℝ)^3)⁻¹ * ∑ x ∈ f.footprint (outerBox R), H x y| ≤ a := by
    rw [abs_mul, abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left (hh y) hp).trans_eq (by field_simp)
  have h₂ := weighted_sum hp hb (f.row_count h) (he y hy)
  rw [Finset.sum_sub_distrib, mul_sub, abs_sub_comm] at h₂
  have hu := (abs_sub _ _).trans (add_le_add h₁ h₂)
  rwa [sub_sub_cancel] at hu

end StressTensor.Affine.Rotated.Frame
end
