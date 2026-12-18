module

public import StressTensor.Affine.Rotated.Basic

/-! The identity orientation recovers the actual affine observation.
The equality works at every positive scale, including even spacings. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated

open QFTInfra.Foundation QFTModel.Ising3D StressTensor.Local
open UniqueCFT.Report
open UniqueCFT.Report.Response

variable {s L M : ℕ}

theorem owner_axis (hs : 0 < s) (i : Site) :
    owner 1 0 (latticePoint (Grid.mesh s) i) = Block.owner s i := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  funext d
  rw [owner, Int.floor_eq_iff, coord, Matrix.transpose_one, Matrix.one_mulVec, sub_zero,
    Grid.mesh_eq s hs, latticePoint, ← div_eq_inv_mul]
  have h := Seam.mem_cell.mp (Block.owner_mem hs i) d
  rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul] at h
  have h' : -(s:ℝ) ≤ 2*((i d:ℝ)-s*(Block.owner s i d:ℝ)) ∧
      2*((i d:ℝ)-s*(Block.owner s i d:ℝ)) < s := by exact_mod_cast h
  constructor
  · rw [← sub_le_iff_le_add, le_div_iff₀ hs']
    linarith
  rw [← lt_sub_iff_add_lt, div_lt_iff₀ hs']
  linarith

theorem domain_axis (hs : 0 < s) (hL : M ≤ L) :
    domain 1 0 s L M = Grid.Box s M := by
  ext i
  rw [mem_domain, Grid.mem_box hs, Grid.mem_box hs, coord, Matrix.transpose_one,
    Matrix.one_mulVec, sub_zero]
  exact and_iff_right_of_imp fun h => h.trans (by exact_mod_cast hL)

theorem cell_axis (hs : 0 < s) (hL : M ≤ L) (i j : Site) :
    i ∈ cell 1 0 s L M j ↔ i ∈ Grid.Box s M ∧ Block.owner s i = j := by
  rw [mem_cell, domain_axis hs hL, owner_axis hs]

theorem cell_label (hs : 0 < s) (hL : M ≤ L) (i : ↥(Grid.Box s M)) (j : Site) :
    i.val ∈ cell 1 0 s L M j ↔ (Affine.label (Grid.Box s M) s 0 i).val = j := by
  rw [cell_axis hs hL, and_iff_right i.property]
  simp [Affine.label]

end StressTensor.Affine.Rotated
end
