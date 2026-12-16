module

public import UniqueCFT.Lattice.Report.ReverseTail
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Geometric separation between the coarse report region and an
arbitrary exterior assignment of fine letters. The buffer contains every
active input, even when the two scales have different parities. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Response.Block
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)

variable {n s j : ℕ} {i z x : Site}

theorem Update.cell_inputs_subset {A : Type} [Fintype A] {φ : A → A} {r m : ℝ}
    (F : Formula φ r m) (hn : 0 < n) (t : ℝ) (H : A → ℝ) (j : ℕ) :
    (F.update hn t H).inputs (box j) ⊆ box (n*(j+2)) := by
  intro i hi
  have hz := mem_box_iff_latticeRadius_le.mp ((F.mem_inputs hn t H _ _).mp hi)
  have hb := (Seam.cell_bounds (owner_mem hn i)).1
  have hc := Nat.mul_le_mul_left n hz
  apply mem_box_iff_latticeRadius_le.mpr
  rw [Nat.mul_add]
  omega

theorem fine_buffer (hs : 0 < s) (hn : 0 < n)
    (hx : x ∈ Seam.cell s i) (hy : x ∈ Seam.cell (s*n) z) (hz : z ∈ box j) :
    i ∈ box (n*(j+2)) := by
  have h₁ := (Seam.cell_bounds hx).2
  have h₂ := (Seam.cell_bounds hy).1
  have h₃ := Nat.mul_le_mul_left (s*n) (mem_box_iff_latticeRadius_le.mp hz)
  have h₄ := Nat.le_mul_of_pos_right s hn
  apply mem_box_iff_latticeRadius_le.mpr
  apply (Nat.mul_le_mul_left_iff hs).mp
  rw [← Nat.mul_assoc, Nat.mul_add]
  omega

theorem buffer_disjoint {E : Finset Site} (hs : 0 < s) (hn : 0 < n)
    (he : Disjoint E (box (n*(j+2)))) :
    ∀ x ∈ E.biUnion (Seam.cell s), x ∉ (box j).biUnion (Seam.cell (s*n)) := by
  intro x hx hy
  obtain ⟨i,hi,hx'⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨z,hz,hy'⟩ := Finset.mem_biUnion.mp hy
  exact Finset.disjoint_left.mp he hi (fine_buffer hs hn hx' hy' hz)

end UniqueCFT.Report
end
