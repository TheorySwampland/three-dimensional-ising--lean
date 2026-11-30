module

public import NonzeroQFT.HankelNormal

/-! Physical geometry of the coordinate and diagonal lattice mirrors. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom

/-- A coordinate mirror changes the sign of exactly one coordinate. -/
theorem coordinateFieldMirror_reflect_apply (i j : Fin 3) (x : Point 2) :
    (coordinateFieldMirror i).reflect x j = if j = i then -x j else x j := by
  by_cases h : j = i <;> simp [coordinateFieldMirror, h]

/-- The coordinate reflection preserves the distance on physical points. -/
theorem coordinateFieldMirror_reflect_isometry (i : Fin 3) :
    Isometry (coordinateFieldMirror i).reflect := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  have hcoord (j : Fin 3) :
      dist ((coordinateFieldMirror i).reflect x j) ((coordinateFieldMirror i).reflect y j) =
        dist (x j) (y j) := by
    by_cases h : j = i
    · simp [coordinateFieldMirror_reflect_apply, h, Real.dist_eq]
    · simp [coordinateFieldMirror_reflect_apply, h]
  apply le_antisymm
  · exact (dist_pi_le_iff dist_nonneg).mpr fun j =>
      (hcoord j).trans_le (dist_le_pi_dist x y j)
  · exact (dist_pi_le_iff dist_nonneg).mpr fun j =>
      (hcoord j).symm.trans_le (dist_le_pi_dist _ _ j)

/-- The positive diagonal mirror exchanges the selected pair of coordinates. -/
theorem diagonalFieldMirror_reflect_apply (i j : Fin 3) (hij : i ≠ j) (x : Point 2)
    (k : Fin 3) : (diagonalFieldMirror i j hij).reflect x k = x (Equiv.swap i j k) := rfl

/-- Exchanging two coordinates preserves the distance on physical points. -/
theorem diagonalFieldMirror_reflect_isometry (i j : Fin 3) (hij : i ≠ j) :
    Isometry (diagonalFieldMirror i j hij).reflect := by
  exact (IsometryEquiv.piCongrLeft' (Y := fun _ : Fin 3 => ℝ) (Equiv.swap i j)).isometry

/-- A negative diagonal mirror is a composition of three isometries. -/
theorem negativeDiagonalFieldMirror_reflect_isometry (i j : Fin 3) (hij : i ≠ j) :
    Isometry (negativeDiagonalFieldMirror i j hij).reflect :=
  (coordinateFieldMirror_reflect_isometry j).comp
    ((diagonalFieldMirror_reflect_isometry i j hij).comp (coordinateFieldMirror_reflect_isometry j))

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
