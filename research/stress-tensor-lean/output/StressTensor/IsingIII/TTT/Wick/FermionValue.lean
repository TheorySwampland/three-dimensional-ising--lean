module

public import StressTensor.IsingIII.TTT.Wick.Fermion

/-! Exact evaluation of the finite Majorana loops. The two orientations
are kept separate until the last addition. -/

@[expose] public section
namespace StressTensor.IsingIII.TTT.Wick

theorem fermion2_nn : fermion2 nTest nTest = -73728 := by decide +kernel

theorem fermion2_ww : fermion2 wTest wTest = -98304 := by decide +kernel

theorem fermionLoop_nnn_forward : fermionLoop nTest nTest nTest (-1) (-1) 2 = 4423680 := by
  decide +kernel

theorem fermionLoop_nnn_reverse : fermionLoop nTest nTest nTest (-2) 1 1 = 4423680 := by
  decide +kernel

theorem fermionLoop_wnw_forward : fermionLoop wTest nTest wTest (-1) (-1) 2 = 1179648 := by
  decide +kernel

theorem fermionLoop_wnw_reverse : fermionLoop wTest wTest nTest (-2) 1 1 = 1179648 := by
  decide +kernel

theorem fermion3_nnn : fermion3 nTest nTest nTest = 8847360 := by
  rw [fermion3, fermionLoop_nnn_forward, fermionLoop_nnn_reverse]
  norm_num

theorem fermion3_wnw : fermion3 wTest nTest wTest = 2359296 := by
  rw [fermion3, fermionLoop_wnw_forward, fermionLoop_wnw_reverse]
  norm_num

/-- One factor of four per vertex, one of 32 per propagator, and
the common factor −1/2 for a closed Majorana loop. -/
theorem fermion2_nn_real :
    -(1 / 2 : ℝ) * (fermion2 nTest nTest : ℝ) / (4 * 32) ^ 2 = 9 / 4 := by
  rw [fermion2_nn]
  norm_num

theorem fermion2_ww_real :
    -(1 / 2 : ℝ) * (fermion2 wTest wTest : ℝ) / (4 * 32) ^ 2 = 3 := by
  rw [fermion2_ww]
  norm_num

/-- The normalized three-point readings include the axial factor eight. -/
theorem fermion3_nnn_real :
    8 * (-(1 / 2 : ℝ)) * (fermion3 nTest nTest nTest : ℝ) / (4 * 32) ^ 3 = -540 / 32 := by
  rw [fermion3_nnn]
  norm_num

theorem fermion3_wnw_real :
    8 * (-(1 / 2 : ℝ)) * (fermion3 wTest nTest wTest : ℝ) / (4 * 32) ^ 3 = -144 / 32 := by
  rw [fermion3_wnw]
  norm_num

end StressTensor.IsingIII.TTT.Wick
