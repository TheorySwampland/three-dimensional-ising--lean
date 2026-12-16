module

public import UniqueCFT.Conformal.Deformation.Partition
public import UniqueCFT.Observation.MaskParameterGrid
public import UniqueCFT.Observation.Entropy.Patch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The dyadic tiling with smooth cutoffs. Each unit cell lies in the
plateau of one cutoff. Near a patch the cell width is comparable to
the width of every cutoff that can be active there. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open Tiling

variable {N K : ℕ} {p q : Position} {z : Index} {w : ℝ} {x : Space}

theorem tile_center_dist (hw : 0 < w) (hx : x ∈ tile w z) :
    ‖x - center w z‖ ≤ w / 2 := by
  rw [pi_norm_le_iff_of_nonneg (half_pos hw).le]
  intro i
  obtain ⟨hl, hr⟩ := hx i
  simp only [Pi.sub_apply, Real.norm_eq_abs, center]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem norm_le_of_cube {r : ℝ} (hr : 0 ≤ r) (hx : x ∈ cube r) : ‖x‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr]
  intro i
  exact abs_le.mpr ⟨(hx i).1, (hx i).2.le⟩

theorem le_norm_of_not_cube {r : ℝ} (hx : x ∉ cube r) : r ≤ ‖x‖ := by
  by_contra! h
  apply hx
  intro i
  have hi : |x i| < r := (norm_le_pi_norm x i).trans_lt h
  exact ⟨(abs_lt.mp hi).1.le, (abs_lt.mp hi).2⟩

def patchCenter (N : ℕ) (p : Position) : Space := center (width N p.1) p.2

def gridCutoff (N : ℕ) (p : Position) : Space → ℝ :=
  cutoff (width N p.1) (patchCenter N p)

theorem gridCutoff_cover (hN : 0 < N) (hx : x ∈ cube (2 ^ K)) :
    ∃ p ∈ grid N K, gridCutoff N p x = 1 := by
  obtain ⟨p, hp, _⟩ := grid_partition hN K hx
  exact ⟨p, hp.1, cutoff_one (width_pos hN _) (tile_center_dist (width_pos hN _) hp.2)⟩

theorem gridCutoff_progress (hN : 0 < N) (hx : x ∈ cube (2 ^ K)) :
    progress (gridCutoff N) (grid N K) x = 1 := by
  obtain ⟨p, hp, he⟩ := gridCutoff_cover hN hx
  exact progress_one hp he

theorem patchCenter_mem (hN : 0 < N) (hp : p ∈ grid N K) :
    patchCenter N p ∈ region p.1 :=
  tile_subset_region hN (mem_grid.mp hp).2 (center_mem_tile (width_pos hN _) _)

theorem patchCenter_norm_le (hN : 0 < N) (hp : p ∈ grid N K) :
    ‖patchCenter N p‖ ≤ 2 * patchRadius p.1 := by
  have hx := region_subset _ (patchCenter_mem hN hp)
  refine (norm_le_of_cube (by positivity) hx).trans ?_
  unfold patchRadius
  rw [mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem patchRadius_le_center (hN : 0 < N) (hp : p ∈ grid N K) (h : p.1 ≠ 0) :
    patchRadius p.1 ≤ ‖patchCenter N p‖ := by
  have hx := patchCenter_mem hN hp
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [hj, region] at hx
  rw [patchRadius, hj, Nat.succ_sub_one]
  exact le_norm_of_not_cube hx.2

theorem four_width_le (hN : 8 ≤ N) (j : ℕ) : 4 * width N j ≤ patchRadius j / 2 := by
  have hn : (8 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N : ℝ) := by linarith
  change 4 * (patchRadius j / N) ≤ _
  rw [← mul_div_assoc, div_le_iff₀ hp]
  nlinarith [patchRadius_ge_one j]

/-- The factor max(1,‖x‖) also handles points in the core. -/
theorem patchRadius_bounds (hN : 8 ≤ N) (hp : p ∈ grid N K)
    (hx : ‖x - patchCenter N p‖ ≤ 4 * width N p.1) :
    patchRadius p.1 ≤ 2 * max 1 ‖x‖ ∧ max 1 ‖x‖ ≤ 3 * patchRadius p.1 := by
  have hn : 0 < N := by omega
  have hw := hx.trans (four_width_le hN _)
  have h₁ := patchRadius_ge_one p.1
  constructor
  · by_cases h : p.1 = 0
    · rw [patchRadius, h]
      simp only [Nat.zero_sub, pow_zero]
      linarith [le_max_left (1 : ℝ) ‖x‖]
    · have h₂ := norm_sub_norm_le (patchCenter N p) x
      rw [norm_sub_rev] at h₂
      linarith [patchRadius_le_center hn hp h, le_max_right (1 : ℝ) ‖x‖]
  · exact max_le (by linarith) (by
      linarith [norm_sub_norm_le x (patchCenter N p), patchCenter_norm_le hn hp])

theorem patch_comparable (hN : 8 ≤ N) (hp : p ∈ grid N K) (hq : q ∈ grid N K)
    (hx : ‖x - patchCenter N p‖ ≤ 4 * width N p.1)
    (hy : ‖x - patchCenter N q‖ ≤ 4 * width N q.1) :
    patchRadius p.1 ≤ 8 * patchRadius q.1 := by
  linarith [(patchRadius_bounds hN hp hx).1, (patchRadius_bounds hN hq hy).2,
    patchRadius_ge_one q.1]

theorem comparable_width (h : patchRadius p.1 ≤ 8 * patchRadius q.1) (N : ℕ) :
    width N p.1 ≤ 8 * width N q.1 := by
  change patchRadius p.1 / N ≤ 8 * (patchRadius q.1 / N)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

theorem comparable_layer {i j : ℕ} (h : patchRadius i ≤ 8 * patchRadius j) : i ≤ j + 4 := by
  unfold patchRadius at h
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add] at h
  have h' := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h
  omega

end UniqueCFT.Observation.Deformation
end
