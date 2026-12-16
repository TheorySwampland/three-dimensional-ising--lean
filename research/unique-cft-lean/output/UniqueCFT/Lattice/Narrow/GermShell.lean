module

public import UniqueCFT.Lattice.Narrow.GermRetreat
import Mathlib.Tactic.Linarith

/-! Positive-thickness three-dimensional reports around the shrunken
planar blocks. A fixed gap separates the entire report footprint from
other footprints, and a second gap separates it from the block itself. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow.Germ

open Set Metric Bornology

variable {l η δ : ℝ} {U : Set ℂ} {z : ℂ} {i j : PlaneSite} {x y : Space}

def innerRadius (l η : ℝ) := l / 2 - 3 * η / 4
def outerRadius (l η : ℝ) := l / 2 - η / 4

/-- Maximum-norm annulus supporting the bulk observations. -/
def shell (l η : ℝ) (i : PlaneSite) : Set Space :=
  {x | dist x (lift (center l i)) ∈ Icc (innerRadius l η) (outerRadius l η)}

/-- The filled outer cube includes the retained sites and their report. -/
def footprint (l η : ℝ) (i : PlaneSite) := closedBall (lift (center l i)) (outerRadius l η)

theorem radius_gaps (l η : ℝ) :
    innerRadius l η - (l / 2 - η) = η / 4 ∧
    outerRadius l η - innerRadius l η = η / 2 ∧
    l / 2 - outerRadius l η = η / 4 := by
  unfold innerRadius outerRadius
  constructor
  · ring
  · constructor <;> ring

theorem innerRadius_pos (hη : 0 < η) (hs : η < l / 10) : 0 < innerRadius l η := by
  unfold innerRadius
  linarith

theorem shell_subset : shell l η i ⊆ footprint l η i :=
  fun _ hx => mem_closedBall.mpr hx.2

theorem core_mem_footprint (hη : 0 < η) (hz : z ∈ core U l η i) :
    lift z ∈ footprint l η i := by
  apply mem_closedBall.mpr
  exact hz.2.trans (by unfold outerRadius; linarith)

theorem core_shell_gap (hz : z ∈ core U l η i) (hx : x ∈ shell l η i) :
    η / 4 ≤ dist (lift z) x := by
  have he := dist_triangle x (lift z) (lift (center l i))
  rw [dist_comm x (lift z)] at he
  linarith only [he, hz.2, hx.1, (radius_gaps l η).1]

/-- Even adjoining squares have positively separated outer cubes. -/
theorem footprint_gap (hl : 0 < l) (hij : i ≠ j)
    (hx : x ∈ footprint l η i) (hy : y ∈ footprint l η j) :
    η / 2 ≤ dist x y := by
  have ha := mem_closedBall.mp hx
  have hb := mem_closedBall.mp hy
  rw [dist_comm] at ha
  linarith only [ha, hb, centers_separated hl hij, (radius_gaps l η).2.2,
    dist_triangle (lift (center l i)) x y, dist_triangle (lift (center l i)) y (lift (center l j))]

theorem shell_disjoint (hl : 0 < l) (hη : 0 < η) (hij : i ≠ j) :
    Disjoint (shell l η i) (shell l η j) := by
  apply Set.disjoint_left.mpr
  intro y hx hy
  have hh := footprint_gap hl hij (shell_subset hx) (shell_subset hy)
  rw [dist_self] at hh
  exact (half_pos hη).not_ge hh

/-- Active cubes are all near U, since each has a witness from U in
the original square. -/
theorem footprint_near (hU : IsBounded U) (hl : 0 < l) (hη : 0 < η)
    (hi : i ∈ cells hU hl) (hx : x ∈ footprint l η i) :
    ∃ z ∈ U, dist x (lift z) < l := by
  obtain ⟨z, hz, he⟩ := (mem_cells hU hl).mp hi
  refine ⟨z, hz, ?_⟩
  have ht := dist_index hl z
  rw [he, dist_comm] at ht
  linarith only [mem_closedBall.mp hx, ht, (radius_gaps l η).2.2, hη,
    dist_triangle x (lift (center l i)) (lift z)]

theorem shell_neighborhood (hU : IsBounded U) (hl : 0 < l) (hη : 0 < η)
    (hδ : l < δ / 20) (hi : i ∈ cells hU hl) :
    shell l η i ⊆ thickening δ (lift '' U) := by
  intro x hx
  obtain ⟨z, hz, he⟩ := footprint_near hU hl hη hi (shell_subset hx)
  exact mem_thickening_iff.mpr ⟨_, mem_image_of_mem lift hz, by linarith⟩

/-- An exterior test at distance δ from U has a uniform positive
margin to every observation cube. -/
theorem footprint_exterior (hU : IsBounded U) (hl : 0 < l) (hη : 0 < η)
    (hδ : l < δ / 20) (hi : i ∈ cells hU hl) (hx : x ∈ footprint l η i)
    (hy : ∀ z ∈ U, δ ≤ dist y (lift z)) :
    δ / 2 ≤ dist y x := by
  obtain ⟨z, hz, he⟩ := footprint_near hU hl hη hi hx
  linarith only [hl, hδ, he, hy _ hz, dist_triangle y x (lift z)]

end UniqueCFT.Narrow.Germ
end
