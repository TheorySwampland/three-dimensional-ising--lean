module

public import NonzeroQFT.MirrorSplit

/-! The coordinate mirrors and the mirrors exchanging any two coordinate axes on the cubic lattice. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- A change of height by at most one cannot join the two open half-spaces. -/
private theorem edge_of_step {u v : ℤ} (hlo : u - 1 ≤ v) (hhi : v ≤ u + 1) :
    (0 ≤ u ∧ 0 ≤ v) ∨ (u ≤ 0 ∧ v ≤ 0) := by omega

/-- The reflection in the coordinate plane through the origin, with positive side
specified by the indicated coordinate. -/
def coordinateMirror (i : Fin 3) : LatticeMirror where
  site := reflectSite i
  height x := x i
  invol := fun x => (reflectSite i).symm_apply_apply x
  height_site x := by simp [reflectSite]
  fixed x hx := by
    funext j
    by_cases hj : j = i <;> simp [reflectSite, hj, hx]
  mem_box := reflectSite_mem_box_iff i
  edge x j := by
    apply edge_of_step <;> simp only [Pi.add_apply, Pi.single_apply] <;> split <;> omega
  weight_invariant := weight_reflectSite i

/-- Coordinate exchange across the plane `x i = x j`. -/
def diagonalSite (i j : Fin 3) : Site ≃ Site where
  toFun x k := x (Equiv.swap i j k)
  invFun x k := x (Equiv.swap i j k)
  left_inv x := funext fun k => by simp
  right_inv x := funext fun k => by simp

theorem diagonalSite_mem_box (i j : Fin 3) (r : ℕ) (x : Site) :
    diagonalSite i j x ∈ box r ↔ x ∈ box r := by
  simp only [box, Fintype.mem_piFinset]
  constructor
  · intro h k
    simpa [diagonalSite] using h (Equiv.swap i j k)
  · intro h k
    exact h _

private theorem diagonalSite_single (i j k : Fin 3) (z : ℤ) :
    diagonalSite i j (Pi.single k z) = Pi.single (Equiv.swap i j k) z := by
  ext h
  simp [diagonalSite, Pi.single_apply, Equiv.swap_apply_eq_iff]

/-- The diagonal plane `x i = x j` separates nearest-neighbor bonds. On the positive
half `x i > x j`, the reflected site is obtained by exchanging these two coordinates. -/
def diagonalMirror (i j : Fin 3) (_hij : i ≠ j) : LatticeMirror where
  site := diagonalSite i j
  height x := x i - x j
  invol := fun x => (diagonalSite i j).symm_apply_apply x
  height_site x := by simp [diagonalSite]
  fixed x hx := by
    have h := sub_eq_zero.mp hx
    ext k
    by_cases hki : k = i
    · simp [hki, diagonalSite, h]
    by_cases hkj : k = j
    · simp [hkj, diagonalSite, h]
    · simp [diagonalSite, Equiv.swap_apply_of_ne_of_ne hki hkj]
  mem_box := diagonalSite_mem_box i j
  edge x k := by
    apply edge_of_step <;> simp only [Pi.add_apply, Pi.single_apply] <;> split <;> split <;> omega
  weight_invariant r β σ := by
    refine weight_eq_of_neighborPerm _ (Equiv.swap i j) ?_ _ β σ
    intro x k
    left
    rw [← diagonalSite_single]
    exact ⟨rfl, rfl⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
