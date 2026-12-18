module

public import StressTensor.Affine.Coarse
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An odd number of fine cells may be grouped into a single coarse
cell. Rounding the cutoff upward gives an integer box in the local grid. -/

@[expose] public section
noncomputable section
namespace StressTensor.Probe.Coarse

open Filter StressTensor.Unit
open scoped Topology

variable {q : ℕ} {h ω : ℝ}

/-- An odd multiple of the nearest odd width, with physical width tending to h. -/
def width (q : ℕ) (h R : ℝ) : ℕ := q * oddWidth (h * R / q)

theorem width_odd (hq : Odd q) (h R : ℝ) : Odd (width q h R) :=
  hq.mul (oddWidth_odd _)

theorem width_distance (hq : Odd q) (hh : 0 < h) {R : ℝ} (hR : 0 < R) :
    |(width q h R : ℝ) / R - h| ≤ (q : ℝ) / R := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hd := oddWidth_distance (show 0 ≤ h * R / q by positivity)
  rw [div_sub' hR.ne', mul_comm R h]
  unfold width
  rw [Nat.cast_mul, abs_div, abs_of_pos hR]
  refine div_le_div_of_nonneg_right ?_ hR.le
  have hu := mul_le_mul_of_nonneg_left hd hq'.le
  rw [mul_one] at hu
  conv_lhs at hu => lhs; rw [← abs_of_pos hq']
  rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hq'.ne'] at hu
  exact hu

theorem width_ratio (hq : Odd q) (hh : 0 < h) :
    Tendsto (fun R => (width q h R : ℝ) / R) atTop (𝓝 h) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    ((tendsto_const_nhds (x := (q : ℝ))).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [Real.dist_eq]
  exact width_distance hq hh hR

theorem width_tendsto (hq : Odd q) (hh : 0 < h) :
    Tendsto (width q h) atTop atTop := by
  refine (tendsto_natCast_atTop_iff (R := ℝ)).mp ?_
  have ht := (width_ratio hq hh).pos_mul_atTop hh tendsto_id
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact div_mul_cancel₀ _ hR.ne'

/-- A real cutoff and its integer ceiling. -/
def cutoff (ω h : ℝ) := 2 * h ^ (-ω)
def boxCutoff (ω h : ℝ) := ⌈cutoff ω h⌉₊

theorem cutoff_gt (ω : ℝ) (hh : 0 < h) : h^(-ω) < cutoff ω h := by
  unfold cutoff
  exact lt_two_mul_self (by positivity)

theorem boxCutoff_gt (ω : ℝ) (hh : 0 < h) :
    h^(-ω) < (boxCutoff ω h : ℝ) :=
  (cutoff_gt ω hh).trans_le (Nat.le_ceil _)

theorem cutoff_small (hω : ω < 1) :
    Tendsto (fun h => h * cutoff ω h) (𝓝[>] 0) (𝓝 0) := by
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht := (hh.rpow_const (Or.inr (sub_pos.mpr hω).le)).const_mul 2
  rw [Real.zero_rpow (sub_pos.mpr hω).ne', mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hp
  have hp' : (0 : ℝ) < h := hp
  rw [cutoff, sub_eq_add_neg, Real.rpow_add hp', Real.rpow_one, mul_left_comm]

theorem boxCutoff_small (hω : ω < 1) :
    Tendsto (fun h => h * (boxCutoff ω h : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht := (cutoff_small hω).add hh
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (cutoff_small hω) ht ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h hp
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (le_of_lt hp)
  filter_upwards [self_mem_nhdsWithin] with h hp
  have hp' : (0 : ℝ) < h := hp
  have hc : 0 ≤ cutoff ω h := (show 0 < h ^ (-ω) by positivity).le.trans (cutoff_gt ω hp').le
  have hu := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one hc).le hp'.le
  rw [mul_add, mul_one] at hu
  exact hu

end StressTensor.Probe.Coarse
end
