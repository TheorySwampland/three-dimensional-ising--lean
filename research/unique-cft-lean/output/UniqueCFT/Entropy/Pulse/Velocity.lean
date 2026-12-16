module

public import UniqueCFT.Entropy.Pulse.Trajectory
public import UniqueCFT.Geometry.Pulse.StepSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The speed bound of a concatenated path does not depend on its length.
Each step uses only the variation of the argument before its endpoint.
Its suffix uses only the variation after that endpoint.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse PulseWord

variable {h τ x y k : ℝ}


theorem abs_strength_le (k : ℝ) (i : Stroke) : |strength k i| ≤ |k| := by
  cases i with
  | flat => simp [strength]
  | pulse i => cases i <;> simp [strength]

theorem span_ge (hh : 0 < h) (i : Stroke) : h ≤ span h i := by
  cases i with
  | flat => rw [span_flat]; linarith
  | pulse => rw [span_pulse]

theorem pathBend_before (k : ℝ) (w : Path) (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1 / 4)
    (hx : x ≤ τ * h) : pathBend h τ k w x = 0 := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    have hx' := hx.trans (mul_le_mul_of_nonneg_right (by linarith : τ ≤ 1 - τ) hh.le)
    have hs : x - span h i ≤ τ * h := by linarith only [hx, span_ge hh i, hh]
    rw [pathBend, ih hs, localRise, max_eq_left (sub_nonpos.mpr hx),
      max_eq_left (sub_nonpos.mpr hx')]
    simp

private theorem rise_truncate (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1 / 4)
    (i : Stroke) (x : ℝ) : localRise h τ x = localRise h τ (min x (span h i)) := by
  rcases le_total x (span h i) with hx | hx
  · rw [min_eq_left hx]
  rw [min_eq_right hx]
  have hs := span_ge hh i
  have ha : τ * h ≤ span h i := (mul_le_of_le_one_left hh.le (by linarith)).trans hs
  have hb : (1 - τ) * h ≤ span h i := (mul_le_of_le_one_left hh.le (by linarith)).trans hs
  rw [localRise, localRise, max_eq_right (sub_nonneg.mpr (ha.trans hx)),
    max_eq_right (sub_nonneg.mpr (hb.trans hx)), max_eq_right (sub_nonneg.mpr ha),
    max_eq_right (sub_nonneg.mpr hb)]
  ring

private theorem suffix_truncate (k : ℝ) (w : Path) (hh : 0 < h) (hτ : 0 < τ)
    (hτ' : τ < 1 / 4) (x : ℝ) : pathBend h τ k w x = pathBend h τ k w (max 0 x) := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right hx]
  have h₀ := (mul_pos hτ hh).le
  rw [max_eq_left hx, pathBend_before k w hh hτ hτ' (hx.trans h₀),
    pathBend_before k w hh hτ hτ' h₀]

private theorem variation_split (x t : ℝ) : min x t + max 0 (x - t) = x := by
  rcases le_total x t with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), add_zero]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h), add_sub_cancel]

theorem pathBend_sub_of_le (k : ℝ) (w : Path) (hh : 0 < h) (hτ : 0 < τ)
    (hτ' : τ < 1 / 4) (hxy : x ≤ y) :
    |pathBend h τ k w y - pathBend h τ k w x| ≤ |k| * (y - x) := by
  induction w generalizing x y with
  | nil => simpa [pathBend] using mul_nonneg (abs_nonneg k) (sub_nonneg.mpr hxy)
  | cons i w ih =>
    let t := span h i
    obtain ⟨hl, hu⟩ := localRise_sub hh hτ' (min_le_min hxy (le_refl t))
    have he := ih (max_le_max (le_refl (0 : ℝ)) (show x - t ≤ y - t by linarith))
    rw [pathBend, pathBend, ← sub_add_sub_comm, ← mul_sub,
      rise_truncate hh hτ hτ' i y, rise_truncate hh hτ hτ' i x,
      suffix_truncate k w hh hτ hτ' (y - span h i), suffix_truncate k w hh hτ hτ' (x - span h i)]
    refine (abs_add_le _ _).trans ((add_le_add (b := |k| * (min y t - min x t)) ?_ he).trans_eq ?_)
    · rw [abs_mul, abs_of_nonneg hl]
      exact mul_le_mul (abs_strength_le k i) hu hl (abs_nonneg _)
    · rw [← mul_add]
      congr 1
      linarith only [variation_split y t, variation_split x t]

theorem pathBend_sub_le (k : ℝ) (w : Path) (x y : ℝ) (hh : 0 < h) (hτ : 0 < τ)
    (hτ' : τ < 1 / 4) :
    |pathBend h τ k w x - pathBend h τ k w y| ≤ |k| * |x - y| := by
  rcases le_total y x with he | he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)]
    exact pathBend_sub_of_le k w hh hτ hτ' he
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr he)]
    exact pathBend_sub_of_le k w hh hτ hτ' he


end UniqueCFT.Entropy.Pulse
end
