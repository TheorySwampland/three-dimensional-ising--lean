module

public import UniqueCFT.Lattice.Report.Response.Block.Residual
import UniqueCFT.Lattice.Observation.CellSupport
import UniqueCFT.Lattice.Report.Seam.Safety
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Relating a centered block of fine cells to the original lattice.
The comparison uses the half-open cell convention and holds with either
parity of the block ratio. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response.Block

open MeasureTheory Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Seam (cell mem_cell)
open scoped Classical

variable {s n : ℕ} {x i : Site}

/-- A centered table with n³ fine entries. -/
def panel (s n : ℕ) := (cell n 0).biUnion (cell s)

/-- The unique cell owning a fine spin. The arbitrary zero-width value
is never used in the estimates. -/
def owner (s : ℕ) (x : Site) : Site :=
  if hs : 0 < s then (Seam.exists_cell hs x).choose else 0

theorem owner_mem (hs : 0 < s) (x : Site) : x ∈ cell s (owner s x) := by
  rw [owner,dite_eq_left hs]
  exact (Seam.exists_cell hs x).choose_spec

theorem owner_eq (hs : 0 < s) (hx : x ∈ cell s i) : owner s x = i :=
  Seam.cell_unique (owner_mem hs x) hx

theorem panel_subset (s : ℕ) (hn : 0 < n) : panel s n ⊆ box (s*n) := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
  have hu := Seam.cell_radius hi
  rw [smul_zero,sub_zero] at hu
  have h := Nat.mul_le_mul_left s hu
  rw [mul_left_comm] at h
  have hb := (Seam.cell_bounds hx).1
  have hs := Nat.le_mul_of_pos_right s hn
  exact mem_box_iff_latticeRadius_le.mpr (by omega)

theorem translated_cell (s : ℕ) (i : Site) : cell s i = translate (s • i) (cell s 0) := by
  rw [cell,cell,smul_zero,Grid.translate_zero]

theorem site_close (hs : 0 < s) (hn : 0 < n) (hx : x ∈ cell s i) :
    dist (latticePoint ((s*n : ℕ) : ℝ)⁻¹ x) (latticePoint (n:ℝ)⁻¹ i) ≤ 1 / (2*n : ℝ) := by
  have he : latticePoint ((s*n : ℕ) : ℝ)⁻¹ (s • i) = latticePoint (n:ℝ)⁻¹ i := by
    ext j
    simp only [latticePoint,Pi.smul_apply,nsmul_eq_mul s (i j),Nat.cast_mul,Int.cast_mul,
      Int.cast_natCast]
    field_simp
  rw [← he]
  have hdist : dist (latticePoint ((s*n : ℕ) : ℝ)⁻¹ x)
      (latticePoint ((s*n : ℕ) : ℝ)⁻¹ (s • i)) =
      ((s*n : ℕ) : ℝ)⁻¹ * latticeRadius (x - s • i) :=
    Observation.site_distance (by positivity) x _
  rw [hdist,Nat.cast_mul]
  have hh : 2 * (latticeRadius (x - s • i) : ℝ) ≤ s := by
    exact_mod_cast Seam.cell_radius hx
  field_simp
  rwa [mul_comm] at hh

theorem panel_of_inside (hs : 0 < s) (hn : 0 < n) {r : ℝ} (hr : r + 1/(2*n : ℝ) < 1/2)
    (hx : ‖latticePoint ((s*n : ℕ) : ℝ)⁻¹ x‖ ≤ r) : x ∈ panel s n := by
  let i := owner s x
  have hi : x ∈ cell s i := owner_mem hs x
  have he : ‖latticePoint (n:ℝ)⁻¹ i‖ ≤ r + 1 / (2*n : ℝ) :=
    by
      have hh := dist_triangle (latticePoint (n:ℝ)⁻¹ i)
        (latticePoint ((s*n : ℕ) : ℝ)⁻¹ x) 0
      rw [dist_zero_right,dist_zero_right,dist_comm,add_comm (dist _ _)] at hh
      exact hh.trans (add_le_add hx (site_close hs hn hi))
  have hp : 0 < r + 1 / (2*n : ℝ) :=
    add_pos_of_nonneg_of_pos ((norm_nonneg _).trans hx) (by positivity)
  have hg := Seam.core_subset_cell (inv_pos.mpr (Nat.cast_pos.mpr hn : (0:ℝ)<n))
    (inv_mul_cancel₀ (by positivity)) hp hr 0
  rw [smul_zero,Grid.translate_zero] at hg
  refine Finset.mem_biUnion.mpr ⟨i,hg ?_,hi⟩
  exact (Annulus.mem_core_iff (by positivity) hp).mpr he

theorem panel_sum (hs : 0 < s) (n : ℕ) (w : Site → ℝ) (σ : SpinConfiguration) :
    sample s (cell n 0) w (cellMean s) σ =
      ((s : ℝ)^3)⁻¹ * ∑ x ∈ panel s n, w (owner s x) * spinValue σ x := by
  have hd : (↑(cell n 0) : Set Site).PairwiseDisjoint (cell s) :=
    fun _ _ _ _ h => Seam.cell_disjoint _ h
  rw [sample,panel, Finset.sum_biUnion hd,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw : (∑ x ∈ cell s i, w (owner s x) * spinValue σ x) =
      w i * ∑ x ∈ cell s i, spinValue σ x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx => by rw [owner_eq hs hx]
  rw [hw,translated_cell,Grid.translate,Finset.sum_map,mul_left_comm]
  rfl

end UniqueCFT.Report.Response.Block
end
