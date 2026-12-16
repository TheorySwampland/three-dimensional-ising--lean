module

public import UniqueCFT.Conformal.Deformation.PartitionStage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same smallness test handles global dyadic layers and a recentered
local patch grid. Only the macroscopic displacement in units of the
refined patch width enters the test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open Tiling

variable {N K j t : ℕ} {r h : ℝ} {z b c : Space}

theorem stage_cost_eq (hN : 0 < N) (hr : 0 < r) (j : ℕ) (b c : Space) :
    patchCost (3 * r * patchRadius j) (r * width N j) overlapBound b c =
      3960 * overlapBound * (N * r * patchRadius j) * ‖b - c‖ := by
  have hd := zero_lt_one.trans_le (patchRadius_ge_one j)
  rw [show width N j = patchRadius j / N from rfl, patchCost]
  field_simp
  ring

theorem stage_step_of_small (hN : 8 ≤ N) (hr : 0 < r) (hh : 0 ≤ h) (z : Space)
    (hj : j ≤ K) (ht : t < layerSize N j)
    (hb : ‖b‖ ≤ 2 * h) (hc : ‖c‖ ≤ 2 * h)
    (hs : 40000 * overlapBound * (N * r * patchRadius j * h) < 1) :
    ∃ p ∈ grid N K, p.1 = j ∧
      PatchStep (3 * r * patchRadius j) (r * width N j) overlapBound z b c (z + r • patchCenter N p)
      (stage N K r z (patchOffset (layerSize N) j + t))
      (stage N K r z (patchOffset (layerSize N) j + t + 1)) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hd := zero_lt_one.trans_le (patchRadius_ge_one j)
  have hB := zero_lt_one.trans_le overlapBound_ge_one
  have h₁ : r * patchRadius j * h ≤ overlapBound * (N * r * patchRadius j * h) := by
    have he := one_le_mul_of_one_le_of_one_le overlapBound_ge_one hn
    calc
      _ ≤ overlapBound * N * (r * patchRadius j * h) :=
        le_mul_of_one_le_left (by positivity) he
      _ = _ := by ring
  have h₂ (u : Space) (hu : ‖u‖ ≤ 2 * h) :
      ‖u‖ * (3 * r * patchRadius j) ≤ 6 * (r * patchRadius j * h) := by
    nlinarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ 3 * r * patchRadius j by positivity)]
  have h₃ : ‖b - c‖ ≤ 4 * h := (norm_sub_le b c).trans (by linarith)
  apply stage_step hN hr z hj ht
  · linarith [h₂ b hb]
  · linarith [h₂ c hc]
  · rw [stage_cost_eq (by omega) hr]
    have he := mul_le_mul_of_nonneg_left h₃
      (show 0 ≤ 3960 * overlapBound * (N * r * patchRadius j) by positivity)
    linarith only [he, h₂ b hb, h₁, hs]

/-- Refining each original cell by a factor k in all three coordinates
sets the microscopic cutoff ratio to 1/k. -/
def refinementThreshold (k : ℕ) : ℝ := (160000 * overlapBound * k)⁻¹

def refinementCost (k : ℕ) : ℝ := 15840 * overlapBound * k

def refinementCount (k : ℕ) : ℝ := 512 * (k : ℝ) ^ 3

theorem refinementThreshold_pos {k : ℕ} (hk : 0 < k) : 0 < refinementThreshold k := by
  have := zero_lt_one.trans_le overlapBound_ge_one
  unfold refinementThreshold
  positivity

theorem refinementCost_pos {k : ℕ} (hk : 0 < k) : 0 < refinementCost k := by
  have := zero_lt_one.trans_le overlapBound_ge_one
  unfold refinementCost
  positivity

theorem refinementCount_pos {k : ℕ} (hk : 0 < k) : 0 < refinementCount k := by
  unfold refinementCount
  positivity

theorem refinement_small {k : ℕ} {X Y : ℝ} (hk : 0 < k)
    (hX : X < refinementThreshold k) (hY : Y ≤ 4 * k * X) :
    40000 * overlapBound * Y < 1 := by
  have hb := zero_lt_one.trans_le overlapBound_ge_one
  rw [refinementThreshold, ← one_div, lt_div_iff₀ (by positivity)] at hX
  linarith only [hX, mul_le_mul_of_nonneg_left hY hb.le]

end UniqueCFT.Observation.Deformation
end
