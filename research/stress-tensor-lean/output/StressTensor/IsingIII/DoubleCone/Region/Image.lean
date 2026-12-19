module

public import StressTensor.IsingIII.DoubleCone.Region.Domain

/-! The time gap and the squared spatial margin identify the images
of the two real-time regions. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open QFTInfra.Foundation

variable {z : Point 2}

theorem g_gap (hz : z ∈ cone) :
    g z 1 - |g z 0| = ((1 - |z 0|) ^ 2 - (z 1 ^ 2 + z 2 ^ 2)) / d z := by
  change (1 + z 0 ^ 2 - z 1 ^ 2 - z 2 ^ 2) / d z - |2 * z 0 / d z| = _
  rw [abs_div, abs_mul, abs_of_pos (d_pos hz), abs_of_pos (by norm_num : (0 : ℝ) < 2), ← sub_div]
  congr 1
  nlinarith only [sq_abs (z 0)]

theorem g_mem (hz : z ∈ cone) : g z ∈ wedge := by
  change |g z 0| < g z 1
  rw [← sub_pos, g_gap hz]
  exact div_pos (sub_pos.mpr (cone_iff.mp hz).2) (d_pos hz)

private theorem inverse_time (hz : z ∈ wedge) :
    |gInv z 0| = 2 * |z 0| / dInv z := by
  change |2 * z 0 / dInv z| = _
  rw [abs_div, abs_mul, abs_of_pos (dInv_pos hz), abs_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem gInv_margin (hz : z ∈ wedge) :
    (1 - |gInv z 0|) ^ 2 - (gInv z 1 ^ 2 + gInv z 2 ^ 2) =
      4 * (z 1 - |z 0|) / dInv z := by
  rw [inverse_time hz]
  change _ - (((z 1 ^ 2 + z 2 ^ 2 - z 0 ^ 2 - 1) / dInv z) ^ 2 + (2 * z 2 / dInv z) ^ 2) = _
  have hd := dInv_pos hz
  field_simp
  unfold dInv
  nlinarith only [sq_abs (z 0)]

theorem gInv_mem (hz : z ∈ wedge) : gInv z ∈ cone := by
  rw [cone_iff]
  constructor
  · rw [inverse_time hz, sub_pos, div_lt_one (dInv_pos hz)]
    exact dInv_gap hz
  · rw [← sub_pos, gInv_margin hz]
    exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hz)) (dInv_pos hz)

theorem g_mapsTo : Set.MapsTo g cone wedge := fun _ hz => g_mem hz

theorem gInv_mapsTo : Set.MapsTo gInv wedge cone := fun _ hz => gInv_mem hz

end StressTensor.IsingIII.DoubleCone
end
