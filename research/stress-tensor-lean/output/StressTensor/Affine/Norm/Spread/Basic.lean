module

public import UniqueCFT.Lattice.Collision.Scale
public import UniqueCFT.Lattice.Overlap.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A nonatomic realization of weighted lattice sites. Each cell is
a cube of radius one eighth of the mesh, so distinct cells remain
separated and the rounding map has no tie. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Spread

open MeasureTheory QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Lattice.Collision (unit)
open UniqueCFT.Overlap (physical_lattice_distance)

def scale (s : ℕ) : ℝ := max 1 (s : ℝ)

theorem scale_pos (s : ℕ) : 0 < scale s := zero_lt_one.trans_le (le_max_left _ _)

theorem scale_eq {s : ℕ} (hs : 0 < s) : scale s = s :=
  max_eq_right (by exact_mod_cast (show 1 ≤ s from hs))

def center (s : ℕ) (i : Site) : Point 2 := latticePoint (scale s)⁻¹ i

def tile (s : ℕ) (i : Site) : Set (Point 2) :=
  Metric.closedBall (center s i) (1 / (8 * scale s))

def region (D : Finset Site) (s : ℕ) : Set (Point 2) :=
  {x | ∃ i ∈ D, x ∈ tile s i}

abbrev Space (D : Finset Site) (s : ℕ) := ↥(region D s)

def site (D : Finset Site) (s : ℕ) (x : Space D s) : Site := x.property.choose

variable {D : Finset Site} {s : ℕ}

theorem site_mem (x : Space D s) : site D s x ∈ D := x.property.choose_spec.1

theorem mem_tile (x : Space D s) : x.val ∈ tile s (site D s x) := x.property.choose_spec.2

theorem center_distance (s : ℕ) (i j : Site) :
    dist (center s i) (center s j) * scale s = (latticeRadius (j-i) : ℝ) := by
  rw [dist_comm, dist_eq_norm, center, center, physical_lattice_distance (scale_pos s),
    div_mul_cancel₀ _ (scale_pos s).ne']

theorem tile_distance {x : Point 2} {i : Site} (h : x ∈ tile s i) :
    dist x (center s i) * scale s ≤ 1/8 := by
  rw [← le_div_iff₀ (scale_pos s), div_div]
  exact Metric.mem_closedBall.mp h

theorem unique_tile {x : Point 2} {i j : Site} (hi : x ∈ tile s i) (hj : x ∈ tile s j) :
    i = j := by
  have he := mul_le_mul_of_nonneg_right
    (dist_triangle_right (center s i) (center s j) x) (scale_pos s).le
  rw [center_distance, add_mul, dist_comm _ x, dist_comm (center s j) x] at he
  by_contra h
  have hl : 1 ≤ (latticeRadius (j-i) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (fun hz => h (sub_eq_zero.mp (latticeRadius_eq_zero.mp hz)).symm)
  linarith only [he, hl, tile_distance hi, tile_distance hj]

theorem site_eq (x : Space D s) (i : Site) :
    site D s x = i ↔ x.val ∈ tile s i :=
  ⟨fun h => h ▸ mem_tile x, unique_tile (mem_tile x)⟩

theorem measurable_site (D : Finset Site) (s : ℕ) : Measurable (site D s) := by
  apply measurable_to_countable'
  intro i
  have he : site D s ⁻¹' {i} = Subtype.val ⁻¹' tile s i :=
    Set.ext fun x => site_eq x i
  rw [he]
  exact Metric.isClosed_closedBall.measurableSet.preimage measurable_subtypeVal

structure Data (ν : CriticalState) (D : Finset Site) (b : Site → ℝ) (s : ℕ)
    (o : Site) (l Q : ℝ) where
  μ : Measure (Space D s)
  finite : IsFiniteMeasure μ
  mass : ∀ i : Site, μ.real {z | site D s z = i} =
    if i ∈ D ∧ (latticeRadius (i-o) : ℝ) ≤ l*s then (b i / unit ν s)^2 else 0
  ball : ∀ (x : Space D s) (r : ℝ), 0 < r →
    μ.real (Metric.closedBall x r) ≤ (Q*r^(3/2 : ℝ))^2
  total : μ.real Set.univ ≤ (Q*l^(3/2 : ℝ))^2
  lower : ∀ x y : Space D s, dist x y * s ≤ (latticeRadius (site D s y - site D s x) : ℝ) + 2
  upper : ∀ x y : Space D s, (latticeRadius (site D s y - site D s x) : ℝ) ≤ dist x y * s + 2
  precise : ∀ x y : Space D s, (latticeRadius (site D s y - site D s x) : ℝ) ≤ 2 * dist x y * s

attribute [instance] Data.finite

end StressTensor.Affine.Spread
end
