module

public import UniqueCFT.Entropy.WordLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Swapping constant blocks in the first half of a palindrome

The padding used for unbalanced subproblems depends only on letter counts.
For balanced halves the score is exactly the original path cost.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord

variable {J : PulseWord → ℝ}

/-- A total extension of the score on balanced halves. -/
def score (J : PulseWord → ℝ) (w : PulseWord) : ℝ := J (mirror (pad w ++ w))

theorem score_eq (J : PulseWord → ℝ) {w : PulseWord} (h : charge w = 0) :
    score J w = J (mirror w) := by
  simp [score, pad_eq_nil h]

theorem Locality.score_xy (h : Locality J) (u v : PulseWord) :
    score J (u ++ xy ++ v) - score J (u ++ yx ++ v) = swapCost J (mirror v) := by
  have hp : pad (u ++ xy ++ v) = pad (u ++ yx ++ v) := by
    simp [pad, xy, yx]
  have hx : xy.reverse = yx := by decide
  have hy : yx.reverse = xy := by decide
  let a := pad (u ++ xy ++ v) ++ u
  have he : Pure (a ++ (xy ++ mirror v ++ yx) ++ a.reverse) := by
    simpa only [a, mirror, List.reverse_append, hx, List.append_assoc] using
      pure_complete (u ++ xy ++ v)
  unfold score
  rw [← hp]
  simpa only [a, mirror, List.reverse_append, hx, hy, List.append_assoc, swapCost] using
    (h.delta_eq (same_pair (mirror v)) a a.reverse he).symm

theorem Locality.score_one (h : Locality J) (u v : PulseWord) :
    score J (u ++ xy ++ v) - score J (u ++ yx ++ v) =
      slope J true * (1 + 2 * (v.count true : ℝ)) +
      slope J false * (1 + 2 * (v.count false : ℝ)) := by
  rw [h.score_xy, h.swapCost_affine]
  simp [mirror]
  ring

/-- Move a single positive pulse past a negative block. -/
theorem Locality.score_row (h : Locality J) (u v : PulseWord) (t : ℕ) :
    score J (u ++ [true] ++ Y t ++ v) - score J (u ++ Y t ++ [true] ++ v) =
      (t : ℝ) * (slope J true * (1 + 2 * (v.count true : ℝ)) +
        slope J false * (t + 2 * (v.count false : ℝ))) := by
  induction t generalizing u with
  | zero => simp [Y]
  | succ t ih =>
    have e := h.score_one u (Y t ++ v)
    have f := ih (u ++ [false])
    have hY : Y (t + 1) = [false] ++ Y t := by
      simp [Y, List.replicate_succ]
    rw [hY]
    simp only [xy, yx, List.append_assoc, List.cons_append, List.nil_append] at e f ⊢
    simp [Y, List.count_replicate] at e f ⊢
    linarith only [e, f]

/-- Exact rectangular sum of the costs of opposite adjacent swaps. -/
theorem Locality.score_block (h : Locality J) (u v : PulseWord) (s t : ℕ) :
    score J (u ++ X s ++ Y t ++ v) - score J (u ++ Y t ++ X s ++ v) =
      (s : ℝ) * t * (slope J true * (s + 2 * (v.count true : ℝ)) +
        slope J false * (t + 2 * (v.count false : ℝ))) := by
  induction s generalizing v with
  | zero => simp [X]
  | succ s ih =>
    have e := h.score_row (u ++ X s) v t
    have f := ih ([true] ++ v)
    have hX : X (s + 1) = X s ++ [true] := List.replicate_succ'
    rw [hX]
    simp [List.append_assoc] at e f ⊢
    linarith only [e, f]

/-- The square gives one constraint on the two slopes. -/
theorem Locality.square (h : Locality J) (m : ℕ) :
    J (mirror (X m ++ Y m)) - J (mirror (Y m ++ X m)) =
      (m : ℝ) ^ 3 * (slope J true + slope J false) := by
  have e := h.score_block [] [] m m
  simp only [List.nil_append, List.append_nil] at e
  rw [score_eq J (by simp [charge, X, Y, List.count_replicate]),
      score_eq J (by simp [charge, X, Y, List.count_replicate])] at e
  rw [e]
  simp
  ring

/-- A different aspect ratio gives the independent constraint. -/
theorem Locality.rectangle (h : Locality J) (m : ℕ) :
    J (mirror (X (2 * m) ++ Y (2 * m))) - J (mirror (X m ++ Y (2 * m) ++ X m)) =
      (m : ℝ) ^ 3 * (2 * (slope J true + 2 * slope J false)) := by
  have e := h.score_block (X m) [] m (2 * m)
  have hx : X m ++ X m = X (2 * m) := by simp [X, two_mul]
  simp only [hx, List.append_nil] at e
  rw [score_eq J (by simp [charge, X, Y, List.count_replicate]),
      score_eq J (by simp [charge, X, Y, List.count_replicate]; ring)] at e
  rw [e]
  simp
  ring

end UniqueCFT.Entropy.PulseWord
end
