module

public import StressTensor.IsingIII.TTT.Wick.Scalar

/-! Exact normalized scalar readings, in units with the common sphere
area removed at every propagator. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

/-- Two Wick pairings restore the stress two-point reading. -/
theorem scalar2_nn_real :
    2 * (scalar2 nTest nTest : ℝ) / (16 * 32) ^ 2 = 9 / 4 := by
  rw [scalar2_nn]
  norm_num

theorem scalar2_ww_real :
    2 * (scalar2 wTest wTest : ℝ) / (16 * 32) ^ 2 = 3 := by
  rw [scalar2_ww]
  norm_num

/-- Eight Wick pairings and the factor eight in the axial reading. -/
theorem scalar3_nnn_real :
    8 * 8 * (scalar3 nTest nTest nTest : ℝ) / (16 * 32) ^ 3 = -675 / 32 := by
  rw [scalar3_nnn]
  norm_num

theorem scalar3_wnw_real :
    8 * 8 * (scalar3 wTest nTest wTest : ℝ) / (16 * 32) ^ 3 = -126 / 32 := by
  rw [scalar3_wnw]
  norm_num

end StressTensor.IsingIII.TTT.Wick
end
