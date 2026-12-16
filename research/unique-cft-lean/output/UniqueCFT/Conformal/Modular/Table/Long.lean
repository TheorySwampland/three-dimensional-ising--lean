module

public import UniqueCFT.Conformal.Modular.Table.Run
public import UniqueCFT.Conformal.Modular.Table.Domain
public import UniqueCFT.Geometry.RayCut.RailShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exact measured profile in the rest frame of a cut inside the
first run of the balanced four-part word. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table

open Geometry.Pulse Geometry.Wedge Geometry.RayCut Entropy.Pulse Entropy.PulseWord Set

variable {R h τ k : ℝ} {m i : ℕ} (s : Speed R h τ k)

abbrev first (m : ℕ) : Path := List.replicate m (.pulse true)

abbrev tail (m : ℕ) : Path := List.replicate (2*m) (.pulse false) ++ first m

abbrev long (m : ℕ) : Path := first m ++ tail m

theorem long_eq (m : ℕ) : long m = Path.pulses (longBlock m) := by
  simp [long, tail, first, Path.pulses, longBlock, X, Y]

theorem long_straight (m : ℕ) : Path.Straight (long m) := by
  rw [long_eq]
  exact Path.straight_pulses (pure_longBlock m)

theorem long_duration (h : ℝ) (m : ℕ) : duration h (long m) = 4*(m*h) := by
  rw [long_eq, duration, Path.endpoint_pulses]
  simp [length_longBlock, mul_assoc]

theorem long_lower (hk : 0 ≤ k) (hi : Middle m i) (y : ℝ) :
    -(R⁻¹ * 13 ^ 2) * (1 + y ^ 2) ≤ rest s (long m) (i*h) y :=
  first_lower s hk (v := tail m) (long_straight m) (long_duration h m).le
    ⟨mul_nonneg (Nat.cast_nonneg _) s.step.le, (hi.bounds s.step).2⟩ y

/-- Horizontal position in the upper plane. -/
def mark (R h τ k : ℝ) (i : ℕ) := i*h + R * (mean τ k * (i*h))

def tilt (h τ k : ℝ) (i : ℕ) := mean τ k * (i*h)

include s in
theorem long_step (hi : i ≤ m) :
    pathBend h τ k (long m) (i*h) = tilt h τ k i ∧
      pathDrift h τ k (long m) (i*h) = mean τ k * (i*h)^2 := by
  have ht : i*h ∈ Icc 0 (m*h) :=
    ⟨mul_nonneg (Nat.cast_nonneg _) s.step.le,
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) s.step.le⟩
  have he := trajectory_run k m true s.step s.shoulder s.short ht
  simp only [strength, ↓reduceIte, bend_end _ _ s.step s.shoulder s.short,
    drift_end _ _ s.step s.shoulder s.short] at he
  have hz := before k (tail m) s.step s.shoulder s.short
    ((sub_nonpos.mpr ht.2).trans (mul_pos s.shoulder s.step).le)
  rw [long, first, pathBend_append, pathDrift_append, duration_run,
    hz.1, hz.2, add_zero, add_zero]
  exact he

theorem mark_eq (hi : i ≤ m) : s.top (long m) (i*h) = mark R h τ k i := by
  rw [s.top_apply, (long_step s hi).1]
  rfl

theorem rest_eq (hi : i ≤ m) :
    rest s (long m) (i*h) =
      rebase (mark R h τ k i) (tilt h τ k i) (s.upperProfile (long m)) := by
  funext y
  rw [rest, s.upperProfile_top, mark_eq s hi, (long_step s hi).1, (long_step s hi).2,
    rebase, mark, tilt]
  ring

end UniqueCFT.Modular.Table
end
