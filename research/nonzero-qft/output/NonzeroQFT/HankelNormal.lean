module

public import NonzeroQFT.HankelPacket

/-! The explicit forward directions of the cubic native mirrors. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom

/-- The coordinate basis vector is a forward normal for its coordinate mirror. -/
theorem coordinate_isForwardNormal (i : Fin 3) :
    IsForwardNormal (coordinateFieldMirror i) (Pi.single i 1) := by
  constructor
  · ext k
    by_cases hk : k = i <;> simp [coordinateFieldMirror, hk]
  · intro t ht x hx
    change x i ≤ 0 at hx
    simpa [coordinateFieldMirror] using sub_nonpos.mpr (hx.trans ht)

/-- The difference of the two coordinate vectors points to the open side `x i > x j`. -/
theorem diagonal_isForwardNormal (i j : Fin 3) (hij : i ≠ j) :
    IsForwardNormal (diagonalFieldMirror i j hij) (Pi.single i 1 - Pi.single j 1) := by
  constructor
  · ext k
    change ((Pi.single i (1:ℝ) - Pi.single j 1) : Point 2) (Equiv.swap i j k) = _
    by_cases hki : k = i
    · subst k; simp [hij, hij.symm]
    by_cases hkj : k = j
    · subst k; simp [hij, hij.symm]
    · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
  · intro t ht x hx
    change x i - x j ≤ 0 at hx
    simp [diagonalFieldMirror, hij, hij.symm]
    linarith

/-- The sum of coordinate vectors points to the open side `x i + x j > 0`. -/
theorem negativeDiagonal_isForwardNormal (i j : Fin 3) (hij : i ≠ j) :
    IsForwardNormal (negativeDiagonalFieldMirror i j hij) (Pi.single i 1 + Pi.single j 1) := by
  constructor
  · let z : Site := Pi.single i 1 + Pi.single j 1
    let v : Point 2 := Pi.single i 1 + Pi.single j 1
    have hgrid : latticePoint 1 z = v := by
      ext k
      simp [latticePoint, z, v, Pi.single_apply]
    calc
      _ = (negativeDiagonalFieldMirror i j hij).reflect (latticePoint 1 z) :=
        congrArg _ hgrid.symm
      _ = latticePoint 1 ((negativeDiagonalMirror i j hij).site z) :=
        (negativeDiagonalFieldMirror i j hij).reflect_grid 1 z
      _ = -v := by
        ext k
        rw [latticePoint_negativeDiagonalMirror_apply, hgrid]
        by_cases hki : k = i
        · simp [v, hki, hij, hij.symm]
        by_cases hkj : k = j
        · simp [v, hkj, hij, hij.symm]
        · simp [v, hki, hkj]
  · intro t ht x hx
    change x i + x j ≤ 0 at hx
    simp [negativeDiagonalFieldMirror, hij, hij.symm]
    linarith

end ConstructiveQFT.Model.Ising3D.ScalingLimit
