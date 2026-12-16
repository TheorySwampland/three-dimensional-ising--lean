module

public import UniqueCFT.Analysis.Rigidity.Profile.RadialParent
public import UniqueCFT.Analysis.Rigidity.Profile.RadialBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Iteration of a one-step estimate from a parent cell. Away from
the exceptional box the loss in passing to the parent is absorbed by
a fixed power of the extent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {ι : Type*} [Fintype ι] {b Q : ℕ} {A C : ℝ}

theorem parent_absorb (hb : 2 ≤ b) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hq : A*(3/4)^Q ≤ 1/2) (f : Grid ι → ℝ)
    (h : ∀ y, 8 ≤ extent y → f y ≤ A*f (parent b y)+C*extent y^Q) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y, f y ≤ D*extent y^Q := by
  obtain ⟨M,hM,hm⟩ := small_grid_bound f
  let D := M+2*C
  have hd : 0 ≤ D := by unfold D; positivity
  have he : A*(3/4)^Q*D+C ≤ D := by
    have ht : 2*C ≤ D := le_add_of_nonneg_left hM
    linarith only [ht,mul_le_mul_of_nonneg_right hq hd]
  refine ⟨D,hd,?_⟩
  intro y
  generalize hN : ⌊extent y⌋₊ = n
  induction n using Nat.strong_induction_on generalizing y with
  | ind n ih =>
    have hy := (extent_pos y).le
    rcases le_or_gt 8 (extent y) with ht|ht
    · have hu := ih _ ((parent_rank hb y ht).trans_eq hN) (parent b y) rfl
      have hp := pow_le_pow_left₀ (extent_pos (parent b y)).le (parent_extent_upper hb y ht) Q
      calc
        _ ≤ A*f (parent b y)+C*extent y^Q := h y ht
        _ ≤ A*(D*(3/4*extent y)^Q)+C*extent y^Q :=
          add_le_add_left (mul_le_mul_of_nonneg_left
            (hu.trans (mul_le_mul_of_nonneg_left hp hd)) ha) _
        _ = (A*(3/4)^Q*D+C)*extent y^Q := by rw [mul_pow]; ring
        _ ≤ D*extent y^Q := mul_le_mul_of_nonneg_right he (pow_nonneg hy _)
    have hr : 1 ≤ extent y := le_add_of_nonneg_right (norm_nonneg (realPoint y))
    exact (hm y ht.le).trans ((show M ≤ D from le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_right hd (one_le_pow₀ hr)))

end UniqueCFT.Rigidity.Profile
end
