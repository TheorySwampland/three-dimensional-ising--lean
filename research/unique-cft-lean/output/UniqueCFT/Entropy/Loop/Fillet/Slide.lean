module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A horizontal slide of a long platform with sublinear end error.
The two endpoints of the telescope can be arbitrarily far away. -/

@[expose] public section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

theorem slide {R δ B m ε : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ) (hsmall : δ*R < ε)
    (F : ℝ → ℝ → ℝ) (hF : ∀ l q, m ≤ l → m ≤ q → |F l q| ≤ B + δ*l) :
    ∃ l q, m ≤ l ∧ m ≤ q ∧ F (l-R) (q+R) - F l q ≤ ε := by
  by_contra! h
  have hi (n : ℕ) (q : ℝ) (hq : m ≤ q) :
      F (m+n*R) q + n*ε ≤ F m (q+n*R) := by
    induction n generalizing q with
    | zero => simp
    | succ n ih =>
      have hn : m ≤ m + ((n:ℝ)+1)*R := le_add_of_nonneg_right (by positivity)
      have hh := h _ q hn hq
      rw [show m+((n:ℝ)+1)*R-R = m+n*R by ring] at hh
      rw [Nat.cast_succ,show q+((n:ℝ)+1)*R = q+R+n*R by ring]
      linarith only [hh,ih (q+R) (hq.trans (le_add_of_nonneg_right hR.le))]
  have he : 0 < ε-δ*R := sub_pos.mpr hsmall
  obtain ⟨n,hn⟩ := exists_nat_gt ((2*(|B|+δ*|m|))/(ε-δ*R))
  rw [div_lt_iff₀ he] at hn
  have hx : m ≤ m+n*R := le_add_of_nonneg_right (by positivity)
  linarith only [hn,hi n m le_rfl,(abs_le.mp (hF _ _ hx le_rfl)).1,
    (abs_le.mp (hF _ _ le_rfl hx)).2,le_abs_self B,
    mul_le_mul_of_nonneg_left (le_abs_self m) hδ]

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
