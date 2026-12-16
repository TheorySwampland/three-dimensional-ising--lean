module

public import UniqueCFT.Lattice.PlaneShell
public import UniqueCFT.Lattice.Pinned.ShellScalar
import Mathlib.Tactic.Linarith

/-!
# Geometry of the two tilted screens

The level function is independent of reflection in time. Two different
slopes are needed to keep the inner and outer records apart by a distance
proportional to their height, even for narrow buffers on long rectangles.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.PlaneShell

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Record

private theorem side_max_diff {x y l X Y d : ℝ} (h : |X - Y| ≤ d) :
    |max (x - X) (X - y - l) - max (x - Y) (Y - y - l)| ≤ d := by
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  rw [max_le_iff, abs_le, abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem r_diff_le (ω : Circle × ℂ) (x y l t : ℝ) (i j : Site) :
    |r ω x y l t i - r ω x y l t j| ≤ 2 * (latticeRadius (i - j) : ℝ) :=
  (abs_max_sub_max_le_max _ _ _ _).trans
    (max_le (side_max_diff (X_diff_le ω i j)) (side_max_diff (Y_diff_le ω i j)))

/-- A signed planar level function with size and buffer parameters.
Only the final covering estimate uses the specific shape of a level set. -/
structure Geometry where
  L : ℝ
  a : ℝ
  level : Site → ℝ
  length_nonneg : 0 ≤ L
  gap_large : 8 ≤ a
  lower : ∀ i, -L / 2 ≤ level i
  diff : ∀ i j, |level i - level j| ≤ 2 * (latticeRadius (i - j) : ℝ)
  reflect : ∀ i, level (reflectSite 0 i) = level i

/-- A rectangle of arbitrary aspect ratio in any observation frame. -/
def rectangle (ω : Circle × ℂ) (x y l t a : ℝ) (hl : 0 ≤ l) (ha : 8 ≤ a) : Geometry where
  L := max l t
  a := a
  level := r ω x y l t
  length_nonneg := hl.trans (le_max_left _ _)
  gap_large := ha
  lower := r_lower ω x y l t
  diff := r_diff_le ω x y l t
  reflect i := by simp [r, X, Y, reflectSite_apply]

namespace Geometry

variable (G : Geometry) {n : ℕ}

/-- The inner surface recedes from the rectangle as height increases. -/
def nearScore (i : Site) : ℝ := G.level i + H i

/-- The outer surface expands with height and is closed by a cap. -/
def farScore (i : Site) : ℝ := max (H i - G.L) (G.level i - H i)

def nearBand (i : Site) : Prop := 3 * G.a ≤ G.nearScore i ∧ G.nearScore i ≤ 5 * G.a

def farBand (i : Site) : Prop := 11 * G.a ≤ G.farScore i ∧ G.farScore i ≤ 13 * G.a

theorem score_order (i : Site) : G.farScore i ≤ G.nearScore i := by
  rw [farScore, nearScore, max_le_iff]
  have hh : 0 ≤ H i := abs_nonneg _
  constructor <;> linarith [G.length_nonneg, G.lower i]

@[simp] theorem nearScore_plane (p : PlaneSite) :
    G.nearScore (planeEmbed p) = G.level (planeEmbed p) := by
  rw [nearScore, H_plane, add_zero]

@[simp] theorem farScore_plane (p : PlaneSite) :
    G.farScore (planeEmbed p) = G.level (planeEmbed p) := by
  rw [farScore, H_plane, sub_zero, zero_sub, max_eq_right]
  linarith [G.length_nonneg, G.lower (planeEmbed p)]

@[simp] theorem nearScore_reflect (i : Site) :
    G.nearScore (reflectSite 0 i) = G.nearScore i := by
  rw [nearScore, nearScore, G.reflect]
  simp [H, reflectSite_apply]

@[simp] theorem farScore_reflect (i : Site) :
    G.farScore (reflectSite 0 i) = G.farScore i := by
  rw [farScore, farScore, G.reflect]
  simp [H, reflectSite_apply]

theorem edge_diff {i j : ↥(box n)} (h : boxJ n i j ≠ 0 ∨ boxJ n j i ≠ 0) :
    |G.nearScore i.val - G.nearScore j.val| ≤ 3 ∧
      |G.farScore i.val - G.farScore j.val| ≤ 3 := by
  have he : (latticeRadius (i.val - j.val) : ℝ) ≤ 1 := by exact_mod_cast radius_edge h
  obtain ⟨h₁,h₂⟩ := abs_le.mp (G.diff i.val j.val)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (H_diff_le i.val j.val)
  constructor
  · rw [nearScore, nearScore, abs_le]
    constructor <;> linarith
  · apply (abs_max_sub_max_le_max _ _ _ _).trans
    rw [max_le_iff, abs_le, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem near_crossing {i j : ↥(box n)} (hi : G.nearScore i.val ≤ 4 * G.a)
    (hj : ¬ G.nearScore j.val ≤ 4 * G.a) (h : boxJ n i j ≠ 0 ∨ boxJ n j i ≠ 0) :
    G.nearBand i.val := by
  obtain ⟨h₁, _⟩ := abs_le.mp (G.edge_diff h).1
  exact ⟨by linarith [G.gap_large], by linarith [G.gap_large]⟩

theorem far_crossing {i j : ↥(box n)} (hi : 12 * G.a ≤ G.farScore i.val)
    (hj : ¬ 12 * G.a ≤ G.farScore j.val) (h : boxJ n i j ≠ 0 ∨ boxJ n j i ≠ 0) :
    G.farBand i.val := by
  obtain ⟨_, h₂⟩ := abs_le.mp (G.edge_diff h).2
  exact ⟨by linarith [G.gap_large], by linarith [G.gap_large]⟩

end Geometry
end UniqueCFT.PlaneShell
end
