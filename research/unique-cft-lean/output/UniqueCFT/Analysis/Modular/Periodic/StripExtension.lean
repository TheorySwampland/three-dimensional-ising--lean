module

public import UniqueCFT.Analysis.Modular.Periodic.StripPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Periodic continuation of two strips with alternating boundary data.
The integer translate is only used to define values. Holomorphicity is
proved in overlapping open double strips. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Strip

open Complex Function

variable {a : ℝ} {F G : ℂ → ℂ}

/-- Bring a point into one period using a vertical translation. -/
def reduce (a : ℝ) (z : ℂ) : ℂ :=
  z - (⌊z.im / (a + a)⌋ : ℂ) * (a * I + a * I)

theorem reduce_mem (ha : 0 < a) (z : ℂ) :
    0 ≤ (reduce a z).im ∧ (reduce a z).im < a + a := by
  have h := add_pos ha ha
  have h₁ := (le_div_iff₀ h).mp (Int.floor_le (z.im / (a + a)))
  have h₂ := (div_lt_iff₀ h).mp (Int.lt_floor_add_one (z.im / (a + a)))
  simp only [reduce, sub_im, mul_im, add_im, ofReal_re, ofReal_im, I_re, I_im,
    Complex.intCast_re, Complex.intCast_im, zero_mul, mul_one, add_zero]
  exact ⟨sub_nonneg.mpr h₁, by linarith⟩

theorem reduce_periodic (ha : 0 < a) :
    Periodic (reduce a) (a * I + a * I) := by
  intro z
  have h : (z + (a * I + a * I)).im / (a + a) = z.im / (a + a) + 1 := by
    simp only [add_im, mul_im, ofReal_re, ofReal_im, I_im, I_re, mul_one, zero_mul, add_zero]
    rw [add_div, div_self (add_pos ha ha).ne']
  rw [reduce, h, Int.floor_add_one, Int.cast_add, Int.cast_one, reduce]
  ring

theorem reduce_eq (z : ℂ) (hl : 0 ≤ z.im) (hr : z.im < a + a) : reduce a z = z := by
  have h := hl.trans_lt hr
  have hf := Int.floor_eq_zero_iff.mpr
    (show z.im / (a + a) ∈ Set.Ico (0 : ℝ) 1 from
      ⟨div_nonneg hl h.le, (div_lt_one h).mpr hr⟩)
  simp only [reduce, hf, Int.cast_zero, zero_mul, sub_zero]

/-- Periodic continuation with two pieces per period. -/
def extend (a : ℝ) (F G : ℂ → ℂ) (z : ℂ) : ℂ :=
  if (reduce a z).im ≤ a then F (reduce a z) else G (reduce a z - a * I)

theorem periodic (ha : 0 < a) (F G : ℂ → ℂ) :
    Periodic (extend a F G) (a * I + a * I) := by
  intro z
  simp only [extend, reduce_periodic ha z]

theorem lower (ha : 0 < a) (F G : ℂ → ℂ) (z : ℂ) (hl : 0 ≤ z.im) (hr : z.im ≤ a) :
    extend a F G z = F z := by
  rw [extend, reduce_eq z hl (by linarith), ite_eq_left hr]

theorem upper (ha : 0 < a)
    (hf : ∀ t : ℝ, F (t + a * I) = G t) (hg : ∀ t : ℝ, G (t + a * I) = F t)
    (z : ℂ) (hl : 0 ≤ z.im) (hr : z.im ≤ a) :
    extend a F G (z + a * I) = G z := by
  have he : (z + a * I).im = z.im + a := by simp
  rcases hr.eq_or_lt with hr | hr
  · have hz : z = z.re + a * I := by rw [← hr, re_add_im]
    conv_lhs => rw [hz, add_assoc, periodic ha F G]
    conv_rhs => rw [hz, hg]
    exact lower ha F G _ le_rfl ha.le
  rw [extend, reduce_eq _ (by linarith) (by linarith)]
  split
  · have hz : (z.re : ℂ) = z := Complex.ext rfl (by rw [ofReal_im]; linarith)
    exact hz ▸ hf z.re
  · rw [add_sub_cancel_right]

theorem bounded (ha : 0 < a) {C D : ℝ}
    (hbF : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ a → ‖F z‖ ≤ C)
    (hbG : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ a → ‖G z‖ ≤ D) (z : ℂ) :
    ‖extend a F G z‖ ≤ max C D := by
  obtain ⟨hl, hr⟩ := reduce_mem ha z
  rw [extend]
  split
  · exact (hbF _ hl ‹_›).trans (le_max_left _ _)
  · refine (hbG _ ?_ ?_).trans (le_max_right _ _)
    all_goals simp only [sub_im, mul_im, ofReal_re, ofReal_im, I_im, I_re, mul_one,
      zero_mul, add_zero]; linarith

end UniqueCFT.Modular.Strip
end
