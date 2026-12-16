module

public import UniqueCFT.Lattice.Report.Seam.Cell
import IsingI.Harnack.Cut

/-! The deep part of a finite set of cells and its adjacent layer.
No rectangularity or connectedness of the set is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Seam

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius latticeRadius_eq_zero)
open IsingI.Harnack (coord_bound radius_triangle)
open scoped Classical

def safe (J : Finset Site) (z : Site) (k : ℕ) : Prop :=
  ∀ y : Site, latticeRadius (y-z) ≤ k → y ∈ J

def deep (J : Finset Site) : Finset Site := J.filter fun z => safe J z 3

def wall (J : Finset Site) : Finset Site := J.filter fun z => safe J z 2 ∧ ¬safe J z 3

variable {J : Finset Site} {x y z w : Site} {k l D : ℕ}

@[simp] theorem mem_deep : z ∈ deep J ↔ z ∈ J ∧ safe J z 3 := Finset.mem_filter

@[simp] theorem mem_wall : z ∈ wall J ↔ z ∈ J ∧ safe J z 2 ∧ ¬safe J z 3 :=
  Finset.mem_filter

theorem safe.mem (h : safe J z k) : z ∈ J := by
  exact h z (by rw [sub_self, latticeRadius_eq_zero.mpr rfl]; exact Nat.zero_le _)

theorem safe.reduce (h : safe J z k) (hle : l ≤ k) : safe J z l :=
  fun y hy => h y (hy.trans hle)

theorem safe.near (h : safe J z k) (hle : l + latticeRadius (w-z) ≤ k) : safe J w l :=
  fun y hy => h y ((radius_triangle y w z).trans ((Nat.add_le_add_right hy _).trans hle))

theorem deep_or_wall (hz : z ∈ deep J) (hw : latticeRadius (w-z) ≤ 1) :
    w ∈ deep J ∨ w ∈ wall J := by
  have hs : safe J w 2 := (mem_deep.mp hz).2.near (by omega)
  by_cases h : safe J w 3
  · exact Or.inl (mem_deep.mpr ⟨h.mem,h⟩)
  · exact Or.inr (mem_wall.mpr ⟨hs.mem,hs,h⟩)

theorem cell_unique (hx : x ∈ cell D z) (hy : x ∈ cell D w) : z = w :=
  Classical.byContradiction fun h => Finset.disjoint_left.mp (cell_disjoint D h) hx hy

/-- Nearest-neighbor sites lie in equal or neighboring coarse cells,
including when the cell side is a single lattice spacing. -/
theorem adjacent_cells (hx : x ∈ cell D z) (hy : y ∈ cell D w)
    (h : latticeRadius (y-x) ≤ 1) : latticeRadius (w-z) ≤ 1 := by
  refine Finset.sup_le fun i _ => ?_
  have hi := mem_cell.mp hx i
  have hj := mem_cell.mp hy i
  have he := (coord_bound _ i).trans h
  simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul D (z i), nsmul_eq_mul D (w i)] at hi hj he ⊢
  by_contra! ht
  rcases (show z i + 2 ≤ w i ∨ w i + 2 ≤ z i by omega) with hzw | hwz
  · have hmul := mul_le_mul_of_nonneg_left hzw (Int.natCast_nonneg D)
    rw [mul_add,mul_two] at hmul
    omega
  · have hmul := mul_le_mul_of_nonneg_left hwz (Int.natCast_nonneg D)
    rw [mul_add,mul_two] at hmul
    omega

end UniqueCFT.Report.Seam
end
