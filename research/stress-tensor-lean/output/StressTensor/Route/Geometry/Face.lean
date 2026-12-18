module

public import StressTensor.Route.Geometry.Axis

/-! The coordinate-mirror quadrant based on the common third axis.
Each positive coordinate step has its original representative among the
edge labels. Boundary nodes are valid even when a color vanishes. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open QFTModel.Ising3D

def grid (N : ℤ) (i j : ℕ) : Site :=
  axis N + Pi.single 0 (i : ℤ) + Pi.single 1 (j : ℤ)

variable {N M : ℤ} {R i j : ℕ}

@[simp] theorem grid_zero (N : ℤ) : grid N 0 0 = axis N := by
  simp [grid]

theorem grid_succ_left (N : ℤ) (i j : ℕ) :
    grid N (i+1) j = grid N i j + Pi.single 0 1 := by
  change node N (i+1) + _ = node N i + _ + _
  rw [node_succ, add_right_comm]

theorem grid_succ_right (N : ℤ) (i j : ℕ) :
    grid N i (j+1) = grid N i j + Pi.single 1 1 := by
  ext d
  by_cases hd : d = 1 <;> simp [grid, hd, add_assoc]

theorem grid_ne_of_ne (hne : N ≠ M) (i j k l : ℕ) :
    grid N i j ≠ grid M k l := by
  intro he
  exact hne (by simpa [grid, axis] using congrFun he 2)

theorem grid_inj (N : ℤ) {i j k l : ℕ} :
    grid N i j = grid N k l ↔ i = k ∧ j = l := by
  constructor
  · intro he
    exact ⟨by simpa [grid, axis] using congrFun he 0, by simpa [grid, axis] using congrFun he 1⟩
  rintro ⟨rfl, rfl⟩
  rfl

theorem grid_valid (hN : N.natAbs ≤ R) (hi : i ≤ R) (hj : j ≤ R) :
    Valid coordinate R (grid N i j) := by
  constructor
  · simp [coordinate, coordinateChamber, grid, axis]
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  intro d
  fin_cases d <;> simp [grid, axis] <;> omega

theorem grid_s (N : ℤ) (i j : ℕ) :
    coordinate.s (grid N i j) = axis N - Pi.single 0 (i : ℤ) + Pi.single 1 (j : ℤ) := by
  ext d
  fin_cases d <;> simp [coordinate, coordinateS, grid, axis]

theorem grid_t (N : ℤ) (i j : ℕ) :
    coordinate.t (grid N i j) = axis N + Pi.single 0 (i : ℤ) - Pi.single 1 (j : ℤ) := by
  ext d
  fin_cases d <;> simp [coordinate, coordinateT, grid, axis]

theorem grid_st (N : ℤ) (i j : ℕ) :
    coordinate.s (coordinate.t (grid N i j)) =
      axis N - Pi.single 0 (i : ℤ) - Pi.single 1 (j : ℤ) := by
  ext d
  fin_cases d <;> simp [coordinate, coordinateS, coordinateT, grid, axis]

theorem grid_open (N : ℤ) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    grid N i j ≠ coordinate.s (grid N i j) ∧ grid N i j ≠ coordinate.t (grid N i j) ∧
    grid N i j ≠ coordinate.s (coordinate.t (grid N i j)) := by
  rw [grid_st, grid_s, grid_t]
  refine ⟨?_, ?_, ?_⟩ <;> intro he
  · have := congrFun he 0
    simp [grid, axis] at this
    omega
  · have := congrFun he 1
    simp [grid, axis] at this
    omega
  · have := congrFun he 0
    simp [grid, axis] at this
    omega

end StressTensor.Route
end
