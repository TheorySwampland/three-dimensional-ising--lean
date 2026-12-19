module

public import StressTensor.IsingIII.DoubleCone.Basic

/-! The open real-time double cone and wedge. Positivity of each
denominator follows from the corresponding strict cone inequality. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open QFTInfra.Foundation

theorem isOpen_cone : IsOpen cone := by
  unfold cone
  exact isOpen_lt ((continuous_apply 0).abs.add
    (((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)).sqrt) continuous_const

theorem isOpen_wedge : IsOpen wedge := by
  unfold wedge
  exact isOpen_lt (continuous_apply 0).abs (continuous_apply 1)

theorem zero_mem_cone : (0 : Point 2) ∈ cone := by simp [cone]

theorem wedge_nonempty : wedge.Nonempty := by
  exact ⟨![0, 1, 0], by norm_num [wedge]⟩

variable {z : Point 2}

theorem cone_iff : z ∈ cone ↔
    0 < 1 - |z 0| ∧ z 1 ^ 2 + z 2 ^ 2 < (1 - |z 0|) ^ 2 := by
  change |z 0| + Real.sqrt (z 1 ^ 2 + z 2 ^ 2) < 1 ↔ _
  rw [add_comm, ← lt_sub_iff_add_lt]
  refine ⟨fun h => ?_, fun h => (Real.sqrt_lt' h.1).mpr h.2⟩
  have ht := (Real.sqrt_nonneg _).trans_lt h
  exact ⟨ht, (Real.sqrt_lt' ht).mp h⟩

theorem cone_axis (hz : z ∈ cone) : |z 0| < 1 - z 1 := by
  have hx : z 1 ≤ Real.sqrt (z 1 ^ 2 + z 2 ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  exact lt_sub_iff_add_lt.mpr ((add_le_add_right hx _).trans_lt hz)

theorem d_pos (hz : z ∈ cone) : 0 < d z := by
  have he := pow_lt_pow_left₀ (cone_axis hz) (abs_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  rw [sq_abs] at he
  exact sub_pos.mpr (he.trans_le (le_add_of_nonneg_right (sq_nonneg _)))

theorem dInv_gap (hz : z ∈ wedge) : 2 * |z 0| < dInv z := by
  change |z 0| < z 1 at hz
  have he := pow_lt_pow_left₀ hz (abs_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  rw [sq_abs] at he
  unfold dInv
  linarith [sq_nonneg (z 2)]

theorem dInv_pos (hz : z ∈ wedge) : 0 < dInv z :=
  lt_of_le_of_lt (mul_nonneg zero_le_two (abs_nonneg _)) (dInv_gap hz)

theorem scale_pos (hz : z ∈ cone) : 0 < scale z := div_pos zero_lt_two (d_pos hz)

theorem invScale_pos (hz : z ∈ wedge) : 0 < invScale z := div_pos zero_lt_two (dInv_pos hz)
end StressTensor.IsingIII.DoubleCone
end
