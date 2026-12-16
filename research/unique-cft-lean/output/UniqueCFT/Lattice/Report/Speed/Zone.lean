module

public import UniqueCFT.Lattice.Report.ReverseBuffer
import NonzeroQFT.AtlasUpperCubeGeometry
import IsingI.Harnack.Cut

/-! An inner group of fine and coarse letters for a comparison at
radius 8r. A fine source is truncated at radius 16r. Every discarded
source is separated from the central coarse cell by r whole layers. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Zone

open QFTModel.Ising3D Response.Block
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open IsingI.Harnack (radius_triangle radius_symm)
open scoped Classical

def near (n r : ℕ) := box (n*(r+4)+16*r)

def inner (r : ℕ) := box (r+4)

variable {n r j : ℕ} {i k z : Site}

theorem inner_radius (hr : 1 ≤ r) : 2*r+5 ≤ 8*r := by omega

theorem near_subset (hn : 32 ≤ n) (hr : 1 ≤ r) (hj : 8*r ≤ j) :
    near n r ⊆ box (n*(j+2)) := by
  intro x hx
  apply mem_box_iff_latticeRadius_le.mpr
  have h₀ := Nat.mul_le_mul_right r hn
  have hu := Nat.mul_le_mul_left n (show 2*r+4 ≤ j+2 by omega)
  rw [Nat.mul_add,Nat.mul_left_comm n 2] at hu
  have hh := mem_box_iff_latticeRadius_le.mp hx
  rw [Nat.mul_add] at hh
  omega

theorem inner_subset (hr : 1 ≤ r) (hj : 8*r ≤ j) : inner r ⊆ box j :=
  fun _ hx => mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hx).trans
    (by omega))

theorem near_owner (hn : 32 ≤ n) (hi : i ∈ near n r) (hz : z ∈ around i (16*r)) :
    owner n z ∈ box (2*r+5) := by
  have h₁ := radius_triangle z i 0
  rw [sub_zero,sub_zero] at h₁
  have h₂ := mem_box_iff_latticeRadius_le.mp hi
  have h₃ := mem_around.mp hz
  have h₄ := Nat.mul_le_mul_right r hn
  apply owner_box (k := 2*r+4) (by omega)
  apply mem_box_iff_latticeRadius_le.mpr
  rw [Nat.mul_add,Nat.mul_left_comm n 2]
  rw [Nat.mul_add] at h₂
  omega

theorem far (hi : i ∉ near n r) (hz : z ∈ around i (16*r)) :
    z ∉ box (n*(r+3)) := by
  intro h
  apply hi
  have h₁ := radius_triangle i z 0
  rw [sub_zero,sub_zero,radius_symm i z] at h₁
  have h₂ := mem_box_iff_latticeRadius_le.mp h
  have h₃ := mem_around.mp hz
  exact mem_box_iff_latticeRadius_le.mpr (h₁.trans ((Nat.add_le_add h₃
    (h₂.trans (Nat.mul_le_mul_left n (show r+3 ≤ r+4 by omega)))).trans_eq (Nat.add_comm _ _)))

theorem inner_owner (hn : 0 < n) (hk : k ∈ inner r) (hz : z ∈ Seam.cell n k) :
    owner n z ∈ box (2*r+5) := by
  rw [owner_eq hn hz]
  exact mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hk).trans (by omega))

theorem outer (hn : 0 < n) (hk : k ∉ inner r) (hz : z ∈ Seam.cell n k) :
    z ∉ box (n*(r+3)) := by
  intro h
  have h₁ := (Seam.cell_bounds hz).2
  have h₂ := mem_box_iff_latticeRadius_le.mp h
  have h₃ : r+5 ≤ latticeRadius k := Nat.lt_of_not_ge (fun h =>
    hk (mem_box_iff_latticeRadius_le.mpr h))
  have h₄ := Nat.mul_le_mul_left n h₃
  rw [Nat.mul_add] at h₂ h₄
  omega

end UniqueCFT.Report.Radial.Zone
end
