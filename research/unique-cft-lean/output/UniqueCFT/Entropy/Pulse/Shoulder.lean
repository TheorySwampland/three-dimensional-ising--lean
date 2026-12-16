module

public import UniqueCFT.Entropy.Pulse.Endpoint
public import UniqueCFT.Entropy.Pulse.Velocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both stationary shoulders are expressed in the corresponding disk
frame. In particular the net displacement used by the word calculation
agrees exactly with the integrated trajectory, including mixed paths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse PulseWord

variable {h τ a : ℝ}

theorem before (k : ℝ) (w : Path) (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1 / 4)
    (ha : a ≤ τ*h) : pathBend h τ k w a = 0 ∧ pathDrift h τ k w a = 0 := by
  induction w generalizing a with
  | nil => exact ⟨rfl,rfl⟩
  | cons i w ih =>
    have h₀ : a ≤ (1-τ)*h := ha.trans (mul_le_mul_of_nonneg_right (by linarith) hh.le)
    have hs := hh.le.trans (span_ge hh i)
    obtain ⟨hb,hc⟩ := ih ((sub_le_self a hs).trans ha)
    simp only [pathBend, pathDrift, hb, hc, localRise, localArea, max_eq_left (sub_nonpos.mpr ha),
      max_eq_left (sub_nonpos.mpr h₀), sub_self, mul_zero, add_zero, and_self]

private theorem stroke_end (k : ℝ) (i : Stroke) (hh : 0 < h) (hτ' : τ < 1 / 4)
    (ha : span h i - τ*h ≤ a) :
    strength k i * localRise h τ a = endBend h τ k [i] ∧
    strength k i * localArea h τ a = endDrift h τ k [i] +
      2 * endBend h τ k [i] * (a - span h i) := by
  have h₀ : (1-τ)*h ≤ a := by linarith only [span_ge hh i, ha]
  have h₁ : τ*h ≤ a :=
    (mul_le_mul_of_nonneg_right (by linarith : τ ≤ 1-τ) hh.le).trans h₀
  rw [endDrift_singleton, endBend_singleton]
  simp only [localRise,localArea,max_eq_right (sub_nonneg.mpr h₁),
    max_eq_right (sub_nonneg.mpr h₀),mean]
  cases i
  · rw [span_pulse]
    constructor <;> ring
  · simp [strength]

theorem after (k : ℝ) (w : Path) (hh : 0 < h) (_hτ : 0 < τ) (hτ' : τ < 1 / 4)
    (ha : duration h w - τ*h ≤ a) :
    pathBend h τ k w a = endBend h τ k w ∧
      pathDrift h τ k w a = endDrift h τ k w +
        2 * endBend h τ k w * (a - duration h w) := by
  induction w generalizing a with
  | nil => simp [pathBend,pathDrift,endBend,endDrift,Path.coords,Path.endpoint,Path.horizontal]
  | cons i w ih =>
    rw [duration_cons] at ha
    obtain ⟨hb,hc⟩ := ih (a := a - span h i) (by linarith only [ha])
    obtain ⟨h₁,h₂⟩ := stroke_end k i hh hτ' (a := a)
      (by linarith only [ha,duration_nonneg hh.le w])
    rw [pathBend, pathDrift, hb, hc, h₁, h₂, show i::w = [i] ++ w from rfl,
      endBend_append, endDrift_append, duration_append, duration_singleton]
    exact ⟨rfl, by ring⟩

theorem trajectory_end (k : ℝ) (w : Path) (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1 / 4) :
    pathBend h τ k w (duration h w) = endBend h τ k w ∧
      pathDrift h τ k w (duration h w) = endDrift h τ k w := by
  simpa using after k w hh hτ hτ' (sub_le_self (duration h w) (mul_pos hτ hh).le)

end UniqueCFT.Entropy.Pulse
end
