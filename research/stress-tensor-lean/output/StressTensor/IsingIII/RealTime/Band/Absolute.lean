module

public import StressTensor.IsingIII.RealTime.Band.Graph
public import Mathlib.Analysis.PSeries

/-! An absolute spectral expansion costs two additional powers of the
shifted generator. In particular a polynomial factor of degree three
can be paired against either side of a fifth-order graph norm. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Band

open UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain Filter Set
open scoped Real InnerProductSpace Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {n : ℕ} {x : E} {f g : TestLine}

/-- Common summation constant for the two spare powers. -/
def cost : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1)^2

theorem cost_summable : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))

theorem cost_pos : 0 < cost :=
  cost_summable.tsum_pos (fun _ => by positivity) 0 (by norm_num)

theorem weighted_proj_le (hU : PositiveSpectrum U) (hx : SmoothVector U x) (k n : ℕ) :
    ((n : ℝ) + 1)^k * ‖proj U n x‖ ≤ ‖(shift U)^[k] x‖ := by
  refine (power_lower hU (proj_mem U n x) k).trans ?_
  rw [← proj_power hx]
  exact norm_proj U n _

theorem absolute_point (hU : PositiveSpectrum U) (hx : SmoothVector U x) (k n : ℕ) :
    ((n : ℝ)+1)^k * ‖proj U n x‖ ≤ 1 / ((n : ℝ)+1)^2 * ‖(shift U)^[k+2] x‖ := by
  calc
    _ = 1 / ((n : ℝ)+1)^2 * (((n : ℝ)+1)^(k+2) * ‖proj U n x‖) := by
      rw [pow_add]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (weighted_proj_le hU hx (k+2) n) (by positivity)

theorem absolute_summable (hU : PositiveSpectrum U) (hx : SmoothVector U x) (k : ℕ) :
    Summable (fun n : ℕ => ((n : ℝ)+1)^k * ‖proj U n x‖) :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (absolute_point hU hx k)
    (cost_summable.mul_right _)

theorem absolute_le (hU : PositiveSpectrum U) (hx : SmoothVector U x) (k : ℕ) :
    (∑' n : ℕ, ((n : ℝ)+1)^k * ‖proj U n x‖) ≤ cost * ‖(shift U)^[k+2] x‖ := by
  rw [cost, ← tsum_mul_right]
  exact (absolute_summable hU hx k).tsum_le_tsum (absolute_point hU hx k)
    (cost_summable.mul_right _)

theorem norm_summable (hU : PositiveSpectrum U) (hx : SmoothVector U x) :
    Summable (fun n => ‖proj U n x‖) := by
  simpa only [pow_zero, one_mul] using absolute_summable hU hx 0

theorem power_norm_summable (hU : PositiveSpectrum U) (hx : SmoothVector U x) (k : ℕ) :
    Summable (fun n => ‖(shift U)^[k] (proj U n x)‖) := by
  simpa only [proj_power hx] using norm_summable hU (power_smooth hx k)

end StressTensor.IsingIII.RealTime.Band
end
