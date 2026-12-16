module

public import UniqueCFT.Lattice.Report.CellUpdate
public import UniqueCFT.Lattice.Report.Null.Resampling.Exchange
import NonzeroQFT.AtlasUpperCubeGeometry

/-! With odd block size the coarse box is an exact union of cells,
including the entire fine central box and no part of another cell. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null.Resampling
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Classical

variable {n m j : ℕ} {i k : Site}

theorem cell_in (hi : i ∈ Seam.cell n k) (hk : k ∈ box m) :
    i ∈ box (n*m+n/2) := by
  have h₁ := (Seam.cell_bounds hi).1
  have h₂ := Nat.mul_le_mul_left n (mem_box_iff_latticeRadius_le.mp hk)
  apply mem_box_iff_latticeRadius_le.mpr
  omega

theorem cell_out (ho : Odd n) (hi : i ∈ Seam.cell n k) (hk : k ∉ box m) :
    i ∉ box (n*m+n/2) := by
  intro hx
  have h₁ := (Seam.cell_bounds hi).2
  have h₂ := mem_box_iff_latticeRadius_le.mp hx
  have h₃ := Nat.mul_le_mul_left n (Nat.succ_le_iff.mpr
    (lt_of_not_ge (mt mem_box_iff_latticeRadius_le.mpr hk)))
  rw [Nat.mul_succ] at h₃
  obtain ⟨t,ht⟩ := ho
  omega

theorem panel_width (n : ℕ) (hm : m ≤ j) :
    n*m + n/2 ≤ n*j + n/2 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hm) _

end UniqueCFT.Report.Arc.Posterior
end
