module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Scalar bounds for the two oblique shells. The horizontal coordinate
is the signed excess beyond the rectangle. Each separation grows at least
proportionally to the depth plus the fixed gap. -/

@[expose] public section
namespace UniqueCFT.PlaneShell

variable {L a x h y k R : ℝ}

/-- The shell lies in a bounded height range and a strip following the
rectangle edges, of width controlled by the current height. -/
theorem shell_size (hL : 0 ≤ L) (ha : 8 ≤ a) (hh : 0 ≤ h) (hx : -L / 2 ≤ x)
    (hz : (3 * a ≤ x + h ∧ x + h ≤ 5 * a) ∨
      (11 * a ≤ max (h - L) (x - h) ∧ max (h - L) (x - h) ≤ 13 * a)) :
    h ≤ L + 13 * a ∧ |x| ≤ 13 * a + h := by
  rw [abs_le]
  rcases hz with ⟨hl, hu⟩ | ⟨hl, hu⟩
  · exact ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨hk, hs⟩ := max_le_iff.mp hu
    rcases le_max_iff.mp hl with he | he <;>
      exact ⟨by linarith, by linarith, by linarith⟩

/-- Both shells are separated from both endpoint regions of the plane. -/
theorem shell_far (hL : 0 ≤ L) (ha : 8 ≤ a) (hh : 0 ≤ h) (hx : -L / 2 ≤ x)
    (hz : (3 * a ≤ x + h ∧ x + h ≤ 5 * a) ∨
      (11 * a ≤ max (h - L) (x - h) ∧ max (h - L) (x - h) ≤ 13 * a))
    (hy : y ≤ a ∨ 15 * a ≤ y) (hr : h ≤ R) (hd : |y - x| ≤ 2 * R) :
    a + h ≤ 32 * R := by
  have hu := (abs_le.mp (shell_size hL ha hh hx hz).2).2
  obtain ⟨hl, hd'⟩ := abs_le.mp hd
  rcases hy with hy | hy
  · rcases hz with ⟨hg, _⟩ | ⟨hg, _⟩
    · linarith
    · rcases le_max_iff.mp hg with hg | hg <;> linarith
  · linarith

/-- The two screens stay apart at different heights as well as at equal
heights. The second screen may be on its top face or an oblique side. -/
theorem screen_far (hL : 0 ≤ L) (ha : 8 ≤ a) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hx : -L / 2 ≤ x) (hl : x + h ≤ 6 * a)
    (hu : 10 * a ≤ max (k - L) (y - k)) (hr : |k - h| ≤ R)
    (hd : |y - x| ≤ 2 * R) : a + h ≤ 32 * R := by
  have hr' := (abs_le.mp hr).2
  have hd' := (abs_le.mp hd).2
  rcases le_max_iff.mp hu with hu | hu <;> linarith

end UniqueCFT.PlaneShell
