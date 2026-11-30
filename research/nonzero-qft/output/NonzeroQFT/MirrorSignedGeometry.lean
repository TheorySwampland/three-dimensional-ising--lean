module

public import NonzeroQFT.MirrorGeometry

/-! Reflections across the cubic-lattice planes `x i + x j = 0`. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- Conjugating coordinate exchange by reflection of the second coordinate gives
reflection across the plane `x i = -x j`. -/
def negativeDiagonalSite (i j : Fin 3) : Site ≃ Site :=
  ((reflectSite j).trans (diagonalSite i j)).trans (reflectSite j)

@[simp] theorem negativeDiagonalSite_apply (i j : Fin 3) (hij : i ≠ j) (x : Site) (k : Fin 3) :
    negativeDiagonalSite i j x k = if k = i then -x j else if k = j then -x i else x k := by
  by_cases hki : k = i
  · subst k
    simp [negativeDiagonalSite, diagonalSite, reflectSite, hij]
  by_cases hkj : k = j
  · subst k
    simp [negativeDiagonalSite, diagonalSite, reflectSite, hij, hki]
  · simp [negativeDiagonalSite, diagonalSite, reflectSite, hki, hkj,
      Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- Lattice reflection in the plane `x i + x j = 0`, oriented by the sum
of the two coordinates. -/
def negativeDiagonalMirror (i j : Fin 3) (hij : i ≠ j) : LatticeMirror where
  site := negativeDiagonalSite i j
  height x := x i + x j
  invol x := by
    funext k
    simp only [negativeDiagonalSite_apply i j hij]
    split <;> simp_all
  height_site x := by simp [negativeDiagonalSite_apply i j hij, hij.symm, add_comm]
  fixed x hx := by
    funext k
    rw [negativeDiagonalSite_apply i j hij]
    split_ifs <;> subst_vars <;> omega
  mem_box r x := by
    unfold negativeDiagonalSite
    simp only [Equiv.trans_apply, reflectSite_mem_box_iff, diagonalSite_mem_box]
  edge x k := by
    simp only [Pi.add_apply, Pi.single_apply]
    split <;> split <;> omega
  weight_invariant r β σ := by
    let F := boxConfigEquiv (reflectSite j) (reflectSite_mem_box_iff j r)
    let S := boxConfigEquiv (diagonalSite i j) (diagonalSite_mem_box i j r)
    change weight β .free (F (S (F σ))) = weight β .free σ
    exact (weight_reflectSite j r β (S (F σ))).trans <|
      ((diagonalMirror i j hij).weight_invariant r β (F σ)).trans (weight_reflectSite j r β σ)

/-- Physical coordinates of a reflected lattice point at any mesh. -/
theorem latticePoint_negativeDiagonalMirror_apply (i j : Fin 3) (hij : i ≠ j)
    (a : ℝ) (x : Site) (k : Fin 3) :
    latticePoint a ((negativeDiagonalMirror i j hij).site x) k =
      if k = i then -(latticePoint a x j) else if k = j then -(latticePoint a x i)
      else latticePoint a x k := by
  simp only [latticePoint, negativeDiagonalMirror, negativeDiagonalSite_apply i j hij]
  split_ifs <;> simp

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
