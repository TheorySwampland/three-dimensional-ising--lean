module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A fixed planar net and logarithmically many dyadic layers. At
radius r every point in the layer is within one r of a net center,
and at least 256 r from the selected tip. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Half

open Metric Set Real

def levels (L : ℝ) : ℕ := ⌈log (2 + L) / log 2⌉₊

def levelCost := 1 + (log 2)⁻¹

def scale (d : ℝ) (j : ℕ) := d * 2 ^ j

variable {L d x : ℝ}

theorem levelCost_pos : 0 < levelCost :=
  add_pos zero_lt_one (inv_pos.mpr (log_pos (by norm_num)))

theorem levels_le (hL : 0 < L) :
    (levels L : ℝ) ≤ levelCost * (1 + log (2 + L)) := by
  have hl : 0 ≤ log (2 + L) := log_nonneg (by linarith)
  have ht : 0 < log 2 := log_pos (by norm_num)
  have he := Nat.ceil_lt_add_one (div_nonneg hl ht.le)
  unfold levels levelCost
  rw [div_eq_mul_inv] at he
  rw [div_eq_mul_inv]
  linarith only [he,hl,inv_pos.mpr ht]

theorem large_layer (hL : 0 < L) (hd : 1 ≤ d) :
    8 * L < 256 * scale d (levels L) := by
  have hl : 0 < 2 + L := by linarith
  have ht : 0 < log 2 := log_pos (by norm_num)
  have hu : 2 + L ≤ (2 : ℝ) ^ levels L := by
    rw [← Real.log_le_log_iff hl (by positivity), Real.log_pow]
    exact (div_le_iff₀ ht).mp (Nat.le_ceil _)
  have hv := le_mul_of_one_le_left (by positivity : 0 ≤ (2 : ℝ) ^ levels L) hd
  unfold scale
  linarith only [hL,hu,hv]

theorem layer (hL : 0 < L) (hd : 1 ≤ d) (hx : 256 * d ≤ x) (hu : x ≤ 8 * L) :
    ∃ j < levels L, 256 * scale d j ≤ x ∧ x ≤ 512 * scale d j := by
  have h : ∃ j, x < 256 * scale d j := ⟨levels L, hu.trans_lt (large_layer hL hd)⟩
  have hh := Nat.find_spec h
  have hle := Nat.find_min' h (hu.trans_lt (large_layer hL hd))
  generalize hj : Nat.find h = j at hh hle
  cases j with
  | zero =>
    simp only [scale, pow_zero, mul_one] at hh
    exact (hx.not_gt hh).elim
  | succ j =>
    refine ⟨j, hle, not_lt.mp (Nat.find_min h (show j < Nat.find h by omega)), ?_⟩
    rw [scale, pow_succ] at hh
    unfold scale
    linarith only [hh]

theorem scale_ge (hd : 1 ≤ d) (j : ℕ) : d ≤ scale d j :=
  le_mul_of_one_le_right (zero_le_one.trans hd) (one_le_pow₀ (by norm_num))

def Mesh (F : Finset ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ 512 → ∃ w ∈ F, ‖z - w‖ ≤ 1

theorem exists_mesh : ∃ F, Mesh F := by
  obtain ⟨X,_,hf,hc⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : ℂ) 512) zero_lt_one
  refine ⟨hf.toFinset, fun z hz => ?_⟩
  obtain ⟨w,hw,hd⟩ := mem_iUnion₂.mp (hc (mem_closedBall.mpr (by rwa [dist_zero_right])))
  exact ⟨w,hf.mem_toFinset.mpr hw, by rw [← dist_eq_norm]; exact (mem_ball.mp hd).le⟩

theorem Mesh.approximate {F : Finset ℂ} (h : Mesh F) {z t : ℂ} {r : ℝ}
    (hr : 0 < r) (hz : ‖z - t‖ ≤ 512 * r) :
    ∃ w ∈ F, ‖z - (t + (r : ℂ) * w)‖ ≤ r := by
  have hd : ‖(z - t) / (r : ℂ)‖ ≤ 512 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact (div_le_iff₀ hr).mpr hz
  obtain ⟨w,hw,hu⟩ := h _ hd
  have he : z - (t + (r : ℂ) * w) = (r : ℂ) * ((z - t) / (r : ℂ) - w) := by
    rw [mul_sub, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
    ring
  refine ⟨w,hw,?_⟩
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  exact mul_le_of_le_one_right hr.le hu

end UniqueCFT.Entropy.Half
end
