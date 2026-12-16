module

public import IsingI.Harnack.Graph

/-! Geometry of the lattice separator in the directed coupling array. -/

@[expose] public section
noncomputable section
namespace IsingI.Harnack

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

theorem coord_bound (x : Site) (i : Fin 3) : (x i).natAbs ≤ latticeRadius x :=
  Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ i)

theorem radius_triangle (x y z : Site) :
    latticeRadius (x-z) ≤ latticeRadius (x-y) + latticeRadius (y-z) := by
  refine Finset.sup_le fun i _ => ?_
  have hu := coord_bound (x-y) i
  have hv := coord_bound (y-z) i
  simp only [Pi.sub_apply] at hu hv ⊢
  omega

theorem radius_symm (x y : Site) :
    latticeRadius (x-y) = latticeRadius (y-x) := by
  rw [← neg_sub y x]
  simp only [latticeRadius, Pi.neg_apply, Int.natAbs_neg]

theorem mem_cube {x o : Site} {s : ℕ} :
    x ∈ translate o (box s) ↔ latticeRadius (x-o) ≤ s :=
  mem_translate.trans mem_box_iff_latticeRadius_le

private theorem bond_length {T : Finset Site} (e : ↥(bonds T)) :
    latticeRadius (((graph T).left e).val - ((graph T).right e).val) ≤ 1 := by
  refine Finset.sup_le fun i _ => ?_
  simp only [left_val, right_val, boxBondTarget, Pi.sub_apply, Pi.add_apply, Pi.single_apply]
  split <;> omega

/-- A bond from the strict interior to the strict exterior of a sphere
would have length greater than one. -/
theorem cut {T : Finset Site} (o : Site) (s : ℕ) (x y : ↥T)
    (hx : latticeRadius (x.val - o) < s) (hy : s < latticeRadius (y.val - o)) :
    coupling (graph T) x y = 0 ∧ coupling (graph T) y x = 0 := by
  have hd := radius_triangle y.val x.val o
  constructor
  · apply coupling_zero
    intro e he h
    have hl := bond_length e
    rw [he, h, radius_symm] at hl
    omega
  · apply coupling_zero
    intro e he h
    have hl := bond_length e
    rw [he, h] at hl
    omega

end IsingI.Harnack
end
