module

public import UniqueCFT.Entropy.SweepSample
public import UniqueCFT.Lattice.Record.Reflection
public import IsingI.Harnack.Cut
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Observation coordinates on the cubic lattice.
The horizontal plane uses a common rotation and translation. The height
is unsigned so both reflected halves have the same coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.PlaneShell

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Entropy

def X (ω : Circle × ℂ) (i : Site) : ℝ := (Sweep.position ω ![i 1, i 2]).re

def Y (ω : Circle × ℂ) (i : Site) : ℝ := (Sweep.position ω ![i 1, i 2]).im

def H (i : Site) : ℝ := |(i 0 : ℝ)|

private theorem raw_le (i j : Site) (k : Fin 3) :
    |(i k : ℝ) - (j k : ℝ)| ≤ (latticeRadius (i - j) : ℝ) := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (IsingI.Harnack.coord_bound (i - j) k)
  rwa [Nat.cast_natAbs, Int.cast_abs, Pi.sub_apply, Int.cast_sub] at h

theorem H_diff_le (i j : Site) : |H i - H j| ≤ (latticeRadius (i - j) : ℝ) :=
  (abs_abs_sub_abs_le _ _).trans (raw_le i j 0)

private theorem norm_position_sub (ω : Circle × ℂ) (i j : Site) :
    ‖Sweep.position ω ![i 1, i 2] - Sweep.position ω ![j 1, j 2]‖ =
      ‖Sweep.embed ![i 1, i 2] - Sweep.embed ![j 1, j 2]‖ := by
  rw [Sweep.position, Sweep.position, ← map_sub, add_sub_add_right_eq_sub,
    LinearIsometryEquiv.norm_map]

theorem norm_le_radius (ω : Circle × ℂ) (i j : Site) :
    ‖Sweep.position ω ![i 1, i 2] - Sweep.position ω ![j 1, j 2]‖ ≤
      2 * (latticeRadius (i - j) : ℝ) := by
  rw [norm_position_sub, two_mul]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, Sweep.embed_re, Sweep.embed_re, Sweep.embed_im, Sweep.embed_im]
  exact add_le_add (raw_le i j 1) (raw_le i j 2)

theorem X_diff_le (ω : Circle × ℂ) (i j : Site) :
    |X ω i - X ω j| ≤ 2 * (latticeRadius (i - j) : ℝ) :=
  (Complex.abs_re_le_norm _).trans (norm_le_radius ω i j)

theorem Y_diff_le (ω : Circle × ℂ) (i j : Site) :
    |Y ω i - Y ω j| ≤ 2 * (latticeRadius (i - j) : ℝ) :=
  (Complex.abs_im_le_norm _).trans (norm_le_radius ω i j)

/-- Horizontal differences in the original axes are bounded uniformly
over every observation frame. -/
theorem horizontal_le_diff (ω : Circle × ℂ) (i j : Site) :
    |(i 1 : ℝ) - (j 1 : ℝ)| ≤ |X ω i - X ω j| + |Y ω i - Y ω j| ∧
    |(i 2 : ℝ) - (j 2 : ℝ)| ≤ |X ω i - X ω j| + |Y ω i - Y ω j| := by
  have h := Complex.norm_le_abs_re_add_abs_im
    (Sweep.position ω ![i 1, i 2] - Sweep.position ω ![j 1, j 2])
  rw [norm_position_sub] at h
  have hx := (Complex.abs_re_le_norm _).trans h
  have hy := (Complex.abs_im_le_norm _).trans h
  rw [Complex.sub_re, Sweep.embed_re, Sweep.embed_re] at hx
  rw [Complex.sub_im, Sweep.embed_im, Sweep.embed_im] at hy
  exact ⟨hx, hy⟩

theorem radius_le_diff (ω : Circle × ℂ) {i j : Site} (hi : 0 ≤ i 0) (hj : 0 ≤ j 0) :
    (latticeRadius (i - j) : ℝ) ≤ |X ω i - X ω j| + |Y ω i - Y ω j| + |H i - H j| := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => ((i - j) k).natAbs)
  rw [latticeRadius, hk, Nat.cast_natAbs, Int.cast_abs, Pi.sub_apply, Int.cast_sub]
  have hh := horizontal_le_diff ω i j
  fin_cases k
  · have hi' : (0 : ℝ) ≤ i 0 := by exact_mod_cast hi
    have hj' : (0 : ℝ) ≤ j 0 := by exact_mod_cast hj
    rw [H, H, abs_of_nonneg hi', abs_of_nonneg hj']
    exact le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))
  · exact hh.1.trans (le_add_of_nonneg_right (abs_nonneg _))
  · exact hh.2.trans (le_add_of_nonneg_right (abs_nonneg _))

theorem radius_le_three (ω : Circle × ℂ) {i j : Site} {h : ℝ}
    (hi : 0 ≤ i 0) (hj : 0 ≤ j 0)
    (hx : |X ω i - X ω j| ≤ h) (hy : |Y ω i - Y ω j| ≤ h) (hh : |H i - H j| ≤ h) :
    (latticeRadius (i - j) : ℝ) ≤ 3 * h := by
  linarith only [radius_le_diff ω hi hj, hx, hy, hh]

theorem radius_edge {n : ℕ} {i j : ↥(box n)}
    (h : Record.boxJ n i j ≠ 0 ∨ Record.boxJ n j i ≠ 0) :
    latticeRadius (i.val - j.val) ≤ 1 := by
  by_contra! hfar
  have hd : latticeRadius (i.val - i.val) < 1 := by simp [latticeRadius]
  rw [IsingI.Harnack.radius_symm] at hfar
  have hh := IsingI.Harnack.cut i.val 1 i j hd hfar
  exact h.elim (fun he => he hh.1) (fun he => he hh.2)

end UniqueCFT.PlaneShell
end
