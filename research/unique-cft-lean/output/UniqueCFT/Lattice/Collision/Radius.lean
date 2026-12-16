module

public import UniqueCFT.Lattice.Collision.Mesh
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing integer radii

A physical width `w` is used at a fixed fraction `1/P`. Inequalities
in the original physical units isolate all rounding losses. The larger
shells used before each transfer can be chosen at four times the width.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Observation.Collision

/-- A smaller lattice radius between half and all of its nominal size. -/
structure Depth (P z : ℝ) (t : ℕ) : Prop where
  large : 4 ≤ t
  upper : P * t ≤ z
  lower : z ≤ 2 * P * t

/-- A shell at a fixed larger multiple of the nominal size. -/
structure Enclosing (z : ℝ) (r : ℕ) : Prop where
  lower : 3 * z ≤ r
  upper : (r : ℝ) ≤ 4 * z

variable {P L A z R w u d : ℝ} {t r b : ℕ}

theorem depth_exists (hp : 0 < P) (hz : 8 * P ≤ z) : ∃ t, Depth P z t := by
  have hz₀ : 0 ≤ z := by linarith
  have hx := (le_div_iff₀ hp).mpr hz
  refine ⟨⌊z / P⌋₊, ?_, ?_, ?_⟩
  · exact Nat.le_floor (by norm_num; linarith)
  · rw [mul_comm]
    exact (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  · rw [mul_right_comm, ← div_le_iff₀ hp]
    linarith [Nat.lt_floor_add_one (z / P)]

theorem enclosing_exists (hz : 1 ≤ z) : ∃ r, Enclosing z r := by
  exact ⟨⌊4 * z⌋₊, by linarith [Nat.lt_floor_add_one (4 * z)],
    Nat.floor_le (by linarith)⟩

namespace Depth

variable (h : Depth P (u * R) t)
include h

theorem pos : 0 < t := by have := h.large; omega

theorem fits (hp : 1 ≤ P) (hl : 0 ≤ L) (hR : 0 < R) (hu : u ≤ 1)
    (hw : 0 < w) (hscale : 2 * P * w ≤ L * u) : Fits L R w t := by
  have hp₀ := zero_lt_one.trans_le hp
  refine ⟨hw, h.pos, ?_, ?_⟩
  · exact (le_mul_of_one_le_left (Nat.cast_nonneg _) hp).trans
      (h.upper.trans (mul_le_of_le_one_left hR.le hu))
  apply le_of_mul_le_mul_left _ (show 0 < 2 * P by positivity)
  calc
    _ = (2 * P * w) * R := by ring
    _ ≤ L * (u * R) := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hscale hR.le
    _ ≤ L * (2 * P * t) := mul_le_mul_of_nonneg_left h.lower hl
    _ = _ := by ring

theorem transfer (hr : Ratios b A P L) (hR : 0 < R) (hd : A * d ≤ 2 * u)
    (hk : (r : ℝ) ≤ 4 * (d * R)) : b * r ≤ t := by
  have hb := hr.b_pos
  have hp := hr.pad_pos
  have ha := hr.sep_pos
  suffices (b : ℝ) * r ≤ t by exact_mod_cast this
  apply le_of_mul_le_mul_left _ ha
  calc
    _ ≤ A * (b * (4 * (d * R))) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hk hb.le) ha.le
    _ = 4 * b * (A * d) * R := by ring
    _ ≤ 4 * b * (2 * u) * R := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd (by positivity)) hR.le
    _ = 8 * b * (u * R) := by ring
    _ ≤ 8 * b * (2 * P * t) := mul_le_mul_of_nonneg_left h.lower (by positivity)
    _ = 16 * b * P * t := by ring
    _ ≤ A * t := mul_le_mul_of_nonneg_right
      ((show 16 * b * P ≤ 128 * b * P by gcongr; norm_num).trans hr.separation)
      (Nat.cast_nonneg _)

end Depth

theorem compare_enclosing {m : ℝ} (h : Depth P z t) (hk : Enclosing u r)
    (hu : u ≤ m * z) (hm : 0 ≤ m) (hL : 8 * m * P ≤ L) :
    (r : ℝ) ≤ L * t := by
  calc
    _ ≤ 4 * (m * (2 * P * t)) := hk.upper.trans (mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul_of_nonneg_left h.lower hm)) (by norm_num))
    _ = 8 * m * P * t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg _)

theorem compare_small (h : Ratios b A P L) (ht : Depth 32 z t) (hk : Enclosing z r) :
    (r : ℝ) ≤ L * t := by
  exact compare_enclosing ht hk (show z ≤ 1 * z by simp)
    zero_le_one (by linarith [h.large])

end UniqueCFT.Lattice.Collision
end
