module

public import UniqueCFT.Geometry.Pulse.Step
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Exact translation to the frame at an arbitrary step boundary. In that
frame the bend is the duration of the active part times the intensity,
and the drift is determined by two truncated squares.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Set Filter
open scoped Topology


variable {h τ k x y a : ℝ}


def localRise (h τ x : ℝ) : ℝ := max 0 (x - τ * h) - max 0 (x - (1 - τ) * h)

def localArea (h τ x : ℝ) : ℝ := max 0 (x - τ * h) ^ 2 - max 0 (x - (1 - τ) * h) ^ 2

private theorem max_scale (hh : 0 < h) (a x : ℝ) :
    max 0 (x / h - a) = max 0 (x - a * h) / h := by
  rw [← max_div_div_right hh.le]
  simp [sub_div, mul_div_cancel_right₀ _ hh.ne']

theorem localRise_scale (hh : 0 < h) (τ x : ℝ) :
    rise τ (x / h) = localRise h τ x / h := by
  rw [rise, max_scale hh, max_scale hh, ← sub_div]
  rfl

theorem localArea_scale (hh : 0 < h) (τ x : ℝ) :
    area τ (x / h) = localArea h τ x / h ^ 2 := by
  rw [area, max_scale hh, max_scale hh, div_pow, div_pow, ← sub_div]
  rfl

private theorem frac_period (m : ℤ) (hh : 0 < h) {x : ℝ} (hx : 0 ≤ x) (hx' : x < h) :
    Int.fract ((m * h + x) / h) = x / h := by
  rw [add_div, mul_div_cancel_right₀ _ hh.ne', Int.fract_intCast_add,
    Int.fract_eq_self.mpr ⟨div_nonneg hx hh.le, (div_lt_one hh).mpr hx'⟩]

theorem bend_frame (k : ℝ) (m : ℤ) (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1 / 4)
    (hx : 0 ≤ x) (hx' : x ≤ h) :
    bend h τ k (m * h + x) = mean τ k * (m * h) + k * localRise h τ x := by
  rcases hx'.eq_or_lt with he | hl
  · subst x
    have he : localRise h τ h / h = 1 - 2 * τ := by
      rw [← localRise_scale hh, div_self hh.ne', rise_end hτ.le (by linarith)]
    rw [bend, add_div, mul_div_cancel_right₀ _ hh.ne', div_self hh.ne',
      Int.fract_intCast_add, Int.fract_one, rise_start hτ.le (by linarith),
      (div_eq_iff hh.ne').mp he]
    unfold mean
    ring
  · rw [bend, frac_period m hh hx hl, localRise_scale hh]
    unfold mean
    field_simp
    ring

theorem drift_frame (k : ℝ) (m : ℤ) (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1 / 4)
    (hx : 0 ≤ x) (hx' : x ≤ h) :
    drift h τ k (m * h + x) =
      mean τ k * (m * h) ^ 2 + 2 * (mean τ k * (m * h)) * x + k * localArea h τ x := by
  rcases hx'.eq_or_lt with he | hl
  · subst x
    have he : localArea h τ h / h ^ 2 = 1 - 2 * τ := by
      rw [← localArea_scale hh, div_self hh.ne', area_end hτ.le (by linarith)]
    rw [drift, add_div, mul_div_cancel_right₀ _ hh.ne', div_self hh.ne',
      Int.fract_intCast_add, Int.fract_one, area_start hτ.le (by linarith),
      (div_eq_iff (sq_pos_of_pos hh).ne').mp he]
    unfold mean
    ring
  · rw [drift, frac_period m hh hx hl, localArea_scale hh]
    unfold mean
    field_simp
    ring


private theorem local_start (hh : 0 < h) (hτ' : τ < 1 / 4) (hx : x ≤ τ * h) :
    localRise h τ x = 0 ∧ localArea h τ x = 0 := by
  have hx' := hx.trans (mul_le_mul_of_nonneg_right (by linarith : τ ≤ 1 - τ) hh.le)
  simp only [localRise, localArea, max_eq_left (sub_nonpos.mpr hx),
    max_eq_left (sub_nonpos.mpr hx'), sub_self, and_self]

private theorem local_end (hh : 0 < h) (hτ' : τ < 1 / 4) (hx : (1 - τ) * h ≤ x) :
    localRise h τ x = (1 - 2 * τ) * h ∧
      localArea h τ x = (1 - 2 * τ) * h * (2 * x - h) := by
  have hx' := (mul_le_mul_of_nonneg_right (by linarith : τ ≤ 1 - τ) hh.le).trans hx
  simp only [localRise, localArea, max_eq_right (sub_nonneg.mpr hx),
    max_eq_right (sub_nonneg.mpr hx')]
  constructor <;> ring

/-- Both adjacent stationary shoulders are described in the same frame. -/
theorem shoulder (k : ℝ) (m : ℤ) (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1 / 4)
    (hx : |x| ≤ τ * h) :
    bend h τ k (m * h + x) = mean τ k * (m * h) ∧
    drift h τ k (m * h + x) =
      mean τ k * (m * h) ^ 2 + 2 * (mean τ k * (m * h)) * x := by
  have h₀ := (abs_le.mp hx).1
  have h₁ := (abs_le.mp hx).2
  have h₂ := mul_le_of_le_one_left hh.le (by linarith : τ ≤ 1)
  rcases le_total 0 x with hp | hp
  · obtain ⟨hb, hd⟩ := local_start hh hτ' h₁
    rw [bend_frame k m hh hτ hτ' hp (h₁.trans h₂),
      drift_frame k m hh hτ hτ' hp (h₁.trans h₂), hb, hd]
    simp
  · have hs : (1 - τ) * h ≤ h + x := by linarith
    have h₃ : 0 ≤ h + x := by linarith
    have h₄ : h + x ≤ h := by linarith
    obtain ⟨hb, hd⟩ := local_end hh hτ' hs
    rw [show (m : ℝ) * h + x = ((m - 1 : ℤ) : ℝ) * h + (h + x) by push_cast; ring,
      bend_frame k (m - 1) hh hτ hτ' h₃ h₄, drift_frame k (m - 1) hh hτ hτ' h₃ h₄, hb, hd]
    push_cast
    unfold mean
    constructor <;> ring

theorem bend_shoulder (k : ℝ) (m : ℤ) (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1 / 4)
    (hx : |x| ≤ τ * h) : bend h τ k (m * h + x) = mean τ k * (m * h) :=
  (shoulder k m hh hτ hτ' hx).1

theorem drift_shoulder (k : ℝ) (m : ℤ) (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1 / 4)
    (hx : |x| ≤ τ * h) :
    drift h τ k (m * h + x) =
      mean τ k * (m * h) ^ 2 + 2 * (mean τ k * (m * h)) * x :=
  (shoulder k m hh hτ hτ' hx).2

/-- Constant intensity on the active middle part. -/
theorem active (k : ℝ) (m : ℤ) (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1 / 4)
    (hx : τ * h ≤ x) (hx' : x ≤ (1 - τ) * h) :
    bend h τ k (m * h + x) = mean τ k * (m * h) + k * (x - τ * h) ∧
    drift h τ k (m * h + x) = mean τ k * (m * h) ^ 2 +
      2 * (mean τ k * (m * h)) * x + k * (x - τ * h) ^ 2 := by
  have h₀ := (mul_pos hτ hh).le.trans hx
  have h₁ := hx'.trans (mul_le_of_le_one_left hh.le (by linarith : 1 - τ ≤ 1))
  rw [bend_frame k m hh hτ hτ' h₀ h₁, drift_frame k m hh hτ hτ' h₀ h₁]
  simp [localRise, localArea, max_eq_right (sub_nonneg.mpr hx), max_eq_left (sub_nonpos.mpr hx')]

end UniqueCFT.Geometry.Pulse
end
