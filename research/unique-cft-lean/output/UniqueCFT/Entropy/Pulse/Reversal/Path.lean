module

public import UniqueCFT.Entropy.Pulse.Position
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reversing a word preserves the shape of every pulse. Both
identities hold on the entire real line, including the affine
extensions before and after the physical interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse PulseWord Set

variable {R h τ k : ℝ}

private theorem positive_parts (x : ℝ) :
    max 0 x - max 0 (-x) = x ∧ max 0 x ^ 2 + max 0 (-x) ^ 2 = x^2 := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonneg.mpr hx)]
    constructor <;> ring
  rw [max_eq_right hx, max_eq_left (neg_nonpos.mpr hx)]
  constructor <;> ring

private theorem reverse_local (h τ a : ℝ) :
    localRise h τ a = (1-2*τ)*h - localRise h τ (h-a) ∧
    localArea h τ a = localArea h τ (h-a) - (1-2*τ)*h*h + 2*(1-2*τ)*h*a := by
  have h₁ := positive_parts (a - τ*h)
  have h₂ := positive_parts (a - (1-τ)*h)
  unfold localRise localArea
  rw [show h-a-τ*h = -(a-(1-τ)*h) by ring, show h-a-(1-τ)*h = -(a-τ*h) by ring]
  constructor
  · linarith only [h₁.1,h₂.1]
  linarith only [h₁.2,h₂.2]

private theorem reverse_stroke (h τ k : ℝ) (i : Stroke) (a : ℝ) :
    strength k i * localRise h τ a =
      endBend h τ k [i] - strength k i * localRise h τ (span h i-a) ∧
    strength k i * localArea h τ a =
      strength k i * localArea h τ (span h i-a) - endDrift h τ k [i] +
        2 * endBend h τ k [i] * a := by
  rw [endDrift_singleton, endBend_singleton, mean]
  cases i with
  | flat => simp [strength]
  | pulse j =>
    rw [span_pulse, (reverse_local h τ a).1, (reverse_local h τ a).2]
    constructor <;> ring

theorem reverse_trajectory (h τ k : ℝ) (w : Path) (a : ℝ) :
    pathBend h τ k w.reverse a = endBend h τ k w - pathBend h τ k w (duration h w-a) ∧
    pathDrift h τ k w.reverse a =
      pathDrift h τ k w (duration h w-a) - endDrift h τ k w + 2 * endBend h τ k w * a := by
  induction w with
  | nil => simp [pathBend,pathDrift,endBend,endDrift,Path.coords,Path.endpoint,Path.horizontal]
  | cons i w ih =>
    rw [List.reverse_cons, pathBend_append, pathDrift_append, duration_reverse, ih.1, ih.2,
      duration_cons, pathBend, pathDrift, pathBend, pathDrift]
    simp only [pathBend, pathDrift, add_zero]
    rw [show i::w = [i] ++ w from rfl, endDrift_append, endBend_append,
      (reverse_stroke h τ k i (a-duration h w)).1,
      (reverse_stroke h τ k i (a-duration h w)).2,
      show span h i - (a-duration h w) = span h i + duration h w - a by ring,
      show span h i + duration h w - a - span h i = duration h w - a by ring]
    constructor <;> ring

theorem Speed.bend_reverse (s : Speed R h τ k) (w : Path) (a : ℝ)
    (_ha : a ∈ Icc 0 (duration h w)) :
    pathBend h τ k w.reverse a =
      pathBend h τ k w (duration h w) - pathBend h τ k w (duration h w - a) := by
  rw [(trajectory_end k w s.step s.shoulder s.short).1, (reverse_trajectory h τ k w a).1]

theorem Speed.drift_reverse (s : Speed R h τ k) (w : Path) (a : ℝ)
    (_ha : a ∈ Icc 0 (duration h w)) :
    pathDrift h τ k w.reverse a = pathDrift h τ k w (duration h w - a) -
      pathDrift h τ k w (duration h w) + 2 * pathBend h τ k w (duration h w) * a := by
  rw [(trajectory_end k w s.step s.shoulder s.short).1,
    (trajectory_end k w s.step s.shoulder s.short).2, (reverse_trajectory h τ k w a).2]

end UniqueCFT.Entropy.Pulse
end
