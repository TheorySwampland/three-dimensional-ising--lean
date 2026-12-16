module

public import UniqueCFT.Conformal.Modular.Table.Long
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Place disjoint translates at actual integer step boundaries. At
fixed support radius the ratio of total physical length to the number
of marked cuts is bounded uniformly over all small steps. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table.Tile

open Geometry.Pulse Entropy.Pulse Filter

variable {R h τ k B : ℝ} {m r M : ℕ} (s : Speed R h τ k)

def spacing (B h : ℝ) : ℕ := ⌊(2*B+1)/h⌋₊ + 1

def count (r M : ℕ) : ℕ := 6*M*r

def indices (r M : ℕ) : Finset ℕ := (Finset.range M).image (fun j => (2*M+j)*r)

def unitLength (B : ℝ) : ℝ := 24*(2*B+2)

theorem spacing_pos (B h : ℝ) : 0 < spacing B h := Nat.succ_pos _

theorem spacing_lower (hh : 0 < h) (B : ℝ) : 2*B+1 < spacing B h * h := by
  rw [spacing, Nat.cast_add, Nat.cast_one]
  exact (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)

theorem spacing_upper (hh : 0 < h) (ht : h ≤ 1) (hB : 0 ≤ B) :
    spacing B h * h ≤ 2*B+2 := by
  have he := (le_div_iff₀ hh).mp (Nat.floor_le (show 0 ≤ (2*B+1)/h by positivity))
  rw [spacing, Nat.cast_add, Nat.cast_one]
  linarith only [he,ht]

theorem indices_card (hr : 0 < r) (M : ℕ) : (indices r M).card = M := by
  rw [indices, Finset.card_image_of_injective, Finset.card_range]
  intro i j h
  exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right hr h)

theorem index_middle {i : ℕ} (hi : i ∈ indices r M) : Middle (count r M) i := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  have h := Finset.mem_range.mp hj
  simp only [count, Middle, ← mul_assoc]
  exact ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ (by omega)⟩

theorem indices_length (hh : 0 < h) (ht : h ≤ 1) (hB : 0 ≤ B) (M : ℕ) :
    4 * (count (spacing B h) M : ℝ) * h ≤
      (indices (spacing B h) M).card * unitLength B := by
  rw [indices_card (spacing_pos _ _), count, unitLength]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (spacing_upper hh ht hB) (Nat.cast_nonneg M : (0:ℝ) ≤ M)]

include s in
theorem mark_sub (hk : 0 < k) {i j : ℕ} (hij : i ≤ j) :
    (j:ℝ)*h - i*h ≤ mark R h τ k j - mark R h τ k i := by
  have hm : 0 < mean τ k := mul_pos (by linarith [s.short]) hk
  have he := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij)
      s.step.le) hm.le) s.radius.le
  unfold mark
  linarith only [he]

include s in
theorem indices_separate (hk : 0 < k) {i j : ℕ}
    (hi : i ∈ indices (spacing B h) M) (hj : j ∈ indices (spacing B h) M) (hne : i ≠ j) :
    2*B+1 < |mark R h τ k j - mark R h τ k i| := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hj
  have hu (u v : ℕ) (huv : u < v) :
      2*B+1 < mark R h τ k ((2*M+v)*spacing B h) - mark R h τ k ((2*M+u)*spacing B h) := by
    have hz : (2*M+u)*spacing B h + spacing B h ≤ (2*M+v)*spacing B h := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    have hw : (((2*M+u)*spacing B h : ℕ) : ℝ) + spacing B h ≤
        (((2*M+v)*spacing B h : ℕ) : ℝ) := by exact_mod_cast hz
    apply lt_of_lt_of_le _ (mark_sub s hk (Nat.le_of_add_right_le hz))
    linarith only [spacing_lower s.step B, mul_le_mul_of_nonneg_right hw s.step.le]
  rcases lt_or_gt_of_ne (show a ≠ b by rintro rfl; exact hne rfl) with hab | hab
  · exact (hu _ _ hab).trans_le (le_abs_self _)
  · rw [abs_sub_comm]
    exact (hu _ _ hab).trans_le (le_abs_self _)

theorem count_tendsto (hh : 0 < h) (hr : 0 < r) :
    Tendsto (fun M : ℕ => (count r M : ℝ)*h) atTop atTop := by
  have hu : Tendsto (fun M : ℕ => (M:ℝ)*(6*r*h)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  refine hu.congr fun M => ?_
  rw [count]
  push_cast
  ring

end UniqueCFT.Modular.Table.Tile
end
