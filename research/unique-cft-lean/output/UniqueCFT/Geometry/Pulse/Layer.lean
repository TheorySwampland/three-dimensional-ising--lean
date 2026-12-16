module

public import UniqueCFT.Geometry.Pulse.RailGuard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Building a finite stack of flat-topped ramps. Each nonzero
increment lies above a part already saturated by all earlier ramps.
The approximation has a pointwise one-sided error; an exact final
retreat will remove this error. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Layer

/-- The unit transition occupies half a layer, leaving a strict buffer
before the next transition starts. -/
def ramp (β : ℝ) (n : ℕ) (t : ℝ) := min β (max 0 (2*(t-n*β)))

def stack (β : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, t => stack β n t + ramp β n t

variable {β t : ℝ} {n : ℕ}

theorem ramp_bounds (hβ : 0 < β) (n : ℕ) (t : ℝ) :
    0 ≤ ramp β n t ∧ ramp β n t ≤ β :=
  ⟨le_min hβ.le (le_max_left _ _), min_le_left _ _⟩

theorem ramp_zero (hβ : 0 < β) (ht : t ≤ n*β) : ramp β n t = 0 := by
  unfold ramp
  rw [max_eq_left (by linarith only [ht] : 2*(t-n*β) ≤ 0), min_eq_right hβ.le]

theorem ramp_full (ht : (n:ℝ)*β + β/2 ≤ t) : ramp β n t = β :=
  min_eq_left ((show β ≤ 2*(t-n*β) by linarith only [ht]).trans (le_max_right _ _))

theorem stack_zero (hβ : 0 < β) (n : ℕ) (ht : t ≤ 0) : stack β n t = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stack, ih, ramp_zero hβ (ht.trans (mul_nonneg (Nat.cast_nonneg _) hβ.le)), add_zero]

theorem stack_full (hβ : 0 < β) (ht : (n:ℝ)*β - β/2 ≤ t) : stack β n t = n*β := by
  induction n with
  | zero => simp [stack]
  | succ n ih =>
    rw [Nat.cast_succ] at ht ⊢
    rw [stack, ih (by linarith), ramp_full (by linarith)]
    ring

theorem stack_bounds (hβ : 0 < β) (n : ℕ) (ht : 0 ≤ t) :
    min (n*β) t ≤ stack β n t ∧ stack β n t ≤ t + β/2 := by
  induction n with
  | zero => simp [stack, ht, add_nonneg ht (half_pos hβ).le]
  | succ n ih =>
    rw [Nat.cast_succ, stack]
    rcases le_total t (n*β) with he | he
    · rw [ramp_zero hβ he, add_zero]
      exact ⟨(min_le_right _ _).trans ((min_eq_right he).symm.le.trans ih.1),ih.2⟩
    rw [stack_full hβ (by linarith)]
    rcases le_total (n*β+β/2) t with hd | hd
    · rw [ramp_full hd]
      exact ⟨(min_le_left _ _).trans (by linarith),by linarith⟩
    · rw [ramp,max_eq_right (by linarith : 0 ≤ 2*(t-n*β)),
        min_eq_right (by linarith : 2*(t-n*β) ≤ β)]
      exact ⟨(min_le_right _ _).trans (by linarith),by linarith⟩

end UniqueCFT.Geometry.Pulse.Layer
end
