module

public import StressTensor.Route.Geometry.Basic

/-! The closed chambers for two diagonal mirrors and two coordinate
mirrors. The absolute normal coordinates distinguish their site orbits. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open QFTModel.Ising3D

def diagonalS (x : Site) : Site := ![x 1, x 0, x 2]
def diagonalT (x : Site) : Site := ![-x 1, -x 0, x 2]
def diagonalChamber (x : Site) : Prop := x 1 ≤ x 0 ∧ -x 1 ≤ x 0

def coordinateS (x : Site) : Site := ![-x 0, x 1, x 2]
def coordinateT (x : Site) : Site := ![x 0, -x 1, x 2]
def coordinateChamber (x : Site) : Prop := 0 ≤ x 0 ∧ 0 ≤ x 1

namespace Geometry

private theorem box_iff (R : ℕ) (x : Site) : x ∈ box R ↔
    (-(R : ℤ) ≤ x 0 ∧ x 0 ≤ R) ∧ (-(R : ℤ) ≤ x 1 ∧ x 1 ≤ R) ∧
    (-(R : ℤ) ≤ x 2 ∧ x 2 ≤ R) := by
  simp [box, Fintype.mem_piFinset, Finset.mem_Icc, Fin.forall_fin_succ]

private theorem diagonal_orbit {x y : Site} (hy : y ∈ orbit diagonalS diagonalT x) :
    |y 0 - y 1| = |x 0 - x 1| ∧ |y 0 + y 1| = |x 0 + x 1| ∧ y 2 = x 2 := by
  simp only [orbit, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl <;>
    simp [diagonalS, diagonalT, abs_eq_max_neg] <;> omega

private theorem coordinate_orbit {x y : Site} (hy : y ∈ orbit coordinateS coordinateT x) :
    |y 0| = |x 0| ∧ |y 1| = |x 1| ∧ y 2 = x 2 := by
  simp only [orbit, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> simp [coordinateS, coordinateT]

theorem diagonal_disjoint {x y : Site} (hx : diagonalChamber x) (hy : diagonalChamber y)
    (hne : x ≠ y) : Disjoint (orbit diagonalS diagonalT x) (orbit diagonalS diagonalT y) := by
  apply Finset.disjoint_left.mpr
  intro z hzx hzy
  have hz := diagonal_orbit hzx
  have hz' := diagonal_orbit hzy
  unfold diagonalChamber at hx hy
  rw [abs_of_nonneg (show 0 ≤ x 0 - x 1 by omega), abs_of_nonneg (show 0 ≤ x 0 + x 1 by omega)] at hz
  rw [abs_of_nonneg (show 0 ≤ y 0 - y 1 by omega), abs_of_nonneg (show 0 ≤ y 0 + y 1 by omega)] at hz'
  apply hne
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk] <;> omega

theorem coordinate_disjoint {x y : Site} (hx : coordinateChamber x) (hy : coordinateChamber y)
    (hne : x ≠ y) : Disjoint (orbit coordinateS coordinateT x) (orbit coordinateS coordinateT y) := by
  apply Finset.disjoint_left.mpr
  intro z hzx hzy
  have hz := coordinate_orbit hzx
  have hz' := coordinate_orbit hzy
  unfold coordinateChamber at hx hy
  rw [abs_of_nonneg hx.1, abs_of_nonneg hx.2] at hz
  rw [abs_of_nonneg hy.1, abs_of_nonneg hy.2] at hz'
  apply hne
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk] <;> omega

/-- Signed permutations preserve the finite free box including its faces. -/
theorem diagonalS_mem (R : ℕ) (x : Site) : diagonalS x ∈ box R ↔ x ∈ box R := by
  simp [box_iff, diagonalS]
  omega

theorem diagonalT_mem (R : ℕ) (x : Site) : diagonalT x ∈ box R ↔ x ∈ box R := by
  simp [box_iff, diagonalT]
  omega

theorem coordinateS_mem (R : ℕ) (x : Site) : coordinateS x ∈ box R ↔ x ∈ box R := by
  simp [box_iff, coordinateS]
  omega

theorem coordinateT_mem (R : ℕ) (x : Site) : coordinateT x ∈ box R ↔ x ∈ box R := by
  simp [box_iff, coordinateT]
  omega

end Geometry

/-- Exchange of coordinates and exchange followed by negation of both. -/
def diagonal : Fold where
  s := diagonalS
  t := diagonalT
  accept := diagonalChamber
  inv_s := by intro x; ext i; fin_cases i <;> simp [diagonalS]
  inv_t := by intro x; ext i; fin_cases i <;> simp [diagonalT]
  comm := by intro x; ext i; fin_cases i <;> simp [diagonalS, diagonalT]
  box_s := (Geometry.diagonalS_mem _ _).mpr
  box_t := (Geometry.diagonalT_mem _ _).mpr
  separate := Geometry.diagonal_disjoint

/-- The first two coordinate reflections, with the closed quadrant. -/
def coordinate : Fold where
  s := coordinateS
  t := coordinateT
  accept := coordinateChamber
  inv_s := by intro x; ext i; fin_cases i <;> simp [coordinateS]
  inv_t := by intro x; ext i; fin_cases i <;> simp [coordinateT]
  comm := by intro x; ext i; fin_cases i <;> simp [coordinateS, coordinateT]
  box_s := (Geometry.coordinateS_mem _ _).mpr
  box_t := (Geometry.coordinateT_mem _ _).mpr
  separate := Geometry.coordinate_disjoint

end StressTensor.Route
end
