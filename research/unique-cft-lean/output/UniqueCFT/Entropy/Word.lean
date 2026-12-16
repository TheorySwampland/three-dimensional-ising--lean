module

public import UniqueCFT.Entropy.WordGrowth

/-!
# Reordering binary pulses in a balanced palindrome

The main comparison is `Locality.block_eq_periods`. Its hypotheses concern
local replacement and two subcubic growth tests at fixed pulse geometry.
The period count in the conclusion is arbitrary.
-/

@[expose] public section
namespace UniqueCFT.Entropy.PulseWord

variable {J : PulseWord → ℝ}

theorem count_sum (w : PulseWord) : w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons i w ih => cases i <;> simp <;> omega

/-- The two halves of a balanced palindrome are themselves balanced. -/
theorem exists_mirror {w : PulseWord} (hp : w.reverse = w) (hc : charge w = 0) :
    ∃ u, w = mirror u ∧ charge u = 0 := by
  let k := w.count true
  have he : w.length - k = k := by
    have := count_sum w
    unfold charge at hc
    dsimp [k]
    omega
  have hs : w = mirror (w.take k) := by
    rw [mirror, List.reverse_take, hp, he, List.take_append_drop]
  refine ⟨w.take k, hs, ?_⟩
  have h : charge (mirror (w.take k)) = 0 := (congrArg charge hs.symm).trans hc
  simp only [mirror, charge_append, charge_reverse] at h
  omega

/-- Any two balanced palindromes of the same length have equal cost. -/
theorem Locality.palindrome_eq (h : Locality J) (g : Growth J) {p q : PulseWord}
    (hp : p.reverse = p) (hq : q.reverse = q) (cp : charge p = 0) (cq : charge q = 0)
    (hl : p.length = q.length) : J p = J q := by
  obtain ⟨u, rfl, hu⟩ := exists_mirror hp cp
  obtain ⟨v, rfl, hv⟩ := exists_mirror hq cq
  apply h.mirror_eq g hu hv
  all_goals
    have := count_sum u
    have := count_sum v
    simp only [mirror, List.length_append, List.length_reverse] at hl
    unfold charge at hu hv
    omega

/-- One four-pulse period. -/
def period : PulseWord := [true, false, false, true]

/-- The alternating path with `m` full periods. -/
def periods (m : ℕ) : PulseWord := (List.replicate m period).flatten

/-- The three long runs with exactly the same pulse counts. -/
def longBlock (m : ℕ) : PulseWord := X m ++ Y (2 * m) ++ X m

theorem periods_succ (m : ℕ) : periods (m + 1) = period ++ periods m := by
  simp [periods, List.replicate_succ]

theorem periods_add (m n : ℕ) : periods (m + n) = periods m ++ periods n := by
  simp [periods, ← List.flatten_append]

theorem reverse_periods (m : ℕ) : (periods m).reverse = periods m := by
  have hr : period.reverse = period := by decide
  simp [periods, List.reverse_flatten, hr]

theorem charge_periods (m : ℕ) : charge (periods m) = 0 := by
  have hc : charge period = 0 := by decide
  induction m with
  | zero => rfl
  | succ m ih => simp [periods_succ, hc, ih]

theorem length_periods (m : ℕ) : (periods m).length = 4 * m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [periods_succ, List.length_append, ih, show period.length = 4 by rfl]; omega

theorem reverse_longBlock (m : ℕ) : (longBlock m).reverse = longBlock m := by
  simp [longBlock, X, Y]

theorem charge_longBlock (m : ℕ) : charge (longBlock m) = 0 := by
  simp [longBlock, X, Y, charge, List.count_replicate]
  omega

theorem length_longBlock (m : ℕ) : (longBlock m).length = 4 * m := by
  simp [longBlock, X, Y]
  omega

theorem pure_of_palindrome {w : PulseWord} (hp : w.reverse = w) (hc : charge w = 0) :
    Pure w := by
  obtain ⟨u, rfl, hu⟩ := exists_mirror hp hc
  exact pure_mirror u hu

theorem pure_periods (m : ℕ) : Pure (periods m) :=
  pure_of_palindrome (reverse_periods m) (charge_periods m)

theorem pure_longBlock (m : ℕ) : Pure (longBlock m) :=
  pure_of_palindrome (reverse_longBlock m) (charge_longBlock m)

/-- Exact long-block to alternating-path comparison for every period count. -/
theorem Locality.block_eq_periods (h : Locality J) (g : Growth J) (m : ℕ) :
    J (longBlock m) = J (periods m) :=
  h.palindrome_eq g (reverse_longBlock m) (reverse_periods m)
    (charge_longBlock m) (charge_periods m) ((length_longBlock m).trans (length_periods m).symm)

end UniqueCFT.Entropy.PulseWord
