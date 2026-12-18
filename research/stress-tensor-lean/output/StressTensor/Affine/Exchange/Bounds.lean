module

public import StressTensor.Affine.Exchange.Mesh
public import StressTensor.Affine.Estimate
public import StressTensor.Affine.Exterior

/-! Common-domain geometry. Every occupied center belongs to the
enlarged footprint, including the centers of cut cells at the boundary. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open QFTModel.Ising3D
open UniqueCFT.Report.Response.Block (cell_subset owner_mem)
open UniqueCFT.Report.Seam (cell_radius radius_mul)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius mem_box_iff_latticeRadius_le box_card_cast)
open IsingI.Harnack (radius_triangle radius_symm)

structure Widths (R : ℝ) (s t : ℕ) : Prop where
  odd : Odd s
  odd' : Odd t
  ordered : s ≤ t
  comparable : t ≤ 3*s
  large : 64*(t:ℝ) ≤ R

variable {s t : ℕ} {R : ℝ} {x y : Site}

theorem widths_of_admissible {r c M L : ℝ} (hw : Admissible r c R s t M L) : Widths R s t := by
  exact ⟨hw.odd, hw.odd', by exact_mod_cast hw.ordered, by exact_mod_cast hw.comparable,
    by linarith only [hw.fits', mul_le_mul_of_nonneg_left hw.cutoff' (Nat.cast_nonneg t)]⟩

theorem Widths.radius (h : Widths R s t) : 64 ≤ R := by
  have ht : 1 ≤ (t:ℝ) := by exact_mod_cast h.odd'.pos
  linarith [h.large]

theorem Widths.pos (h : Widths R s t) : 0 < R := by linarith [h.radius]

theorem Widths.small (h : Widths R s t) : (s:ℝ) ≤ R/64 := by
  have hl : (s:ℝ) ≤ t := by exact_mod_cast h.ordered
  linarith [h.large]

theorem Widths.small' (h : Widths R s t) : (t:ℝ) ≤ R/64 := by linarith [h.large]

theorem radius_of_mem {u : ℝ} (hu : 0 ≤ u) (hx : x ∈ box ⌊u⌋₊) :
    (latticeRadius x : ℝ) ≤ u :=
  (Nat.cast_le.mpr (mem_box_iff_latticeRadius_le.mp hx)).trans (Nat.floor_le hu)

theorem mem_of_radius {u : ℝ} (hx : (latticeRadius x : ℝ) ≤ u) :
    x ∈ box ⌊u⌋₊ := mem_box_iff_latticeRadius_le.mpr (Nat.le_floor hx)

theorem offset_mem (hR : 0 < R) (hs : (s:ℝ) ≤ R/64) (o : Offset s) : o.val ∈ outerBox R :=
  mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp
    (cell_subset s o.property)).trans (Nat.le_floor (by linarith)))

theorem triangle (x y z : Site) :
    (latticeRadius (x-z):ℝ) ≤ latticeRadius (x-y) + (latticeRadius (y-z):ℝ) := by
  exact_mod_cast radius_triangle x y z

theorem triangle_zero (x y : Site) :
    (latticeRadius x:ℝ) ≤ latticeRadius (x-y) + (latticeRadius y:ℝ) := by
  simpa only [sub_zero] using triangle x y 0

theorem triangle_origin (x y : Site) :
    (latticeRadius (x-y):ℝ) ≤ latticeRadius x + (latticeRadius y:ℝ) := by
  simpa only [radius_symm 0 y, sub_zero] using triangle x 0 y

theorem occupied_inside (hR : 0 < R) (hs : 0 < s) (hr : (s:ℝ) ≤ R/64)
    (hx : x ∈ outerBox R) {o i : Site}
    (hi : UniqueCFT.Report.Response.Block.owner s (x-o) = i) :
    o + s • i ∈ box ⌊R/3⌋₊ := by
  have h := owner_mem hs (x-o)
  rw [hi] at h
  have hd := cell_radius h
  rw [sub_sub] at hd
  have he : (latticeRadius (x-(o + s • i)):ℝ) ≤ s := by exact_mod_cast (by omega :
    latticeRadius (x-(o + s • i)) ≤ s)
  have ht := triangle_zero (o + s • i) x
  rw [radius_symm _ x] at ht
  exact mem_of_radius (by linarith only [he, ht, hr, radius_of_mem (by positivity) hx, hR])

theorem footprint_inside (hR : 0 < R) (hs : 0 < s) (hr : (s:ℝ) ≤ R/64)
    (hx : x ∈ footprint (outerBox R) s) : x ∈ box ⌊R/3⌋₊ := by
  obtain ⟨⟨o,j⟩,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨a,ha,he⟩ := (mem_centers hs (offset_mem hR hr o)).mp j.property
  exact occupied_inside hR hs hr ha he

theorem Widths.rows_inside (h : Widths R s t) (m : Mode)
    (hy : y ∈ footprint (outerBox R) t) (hx : x ∈ m.rows (outerBox R) s t y) :
    x ∈ box ⌊R/3⌋₊ := by
  cases m
  · exact footprint_inside h.pos h.odd.pos h.small hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  rcases Finset.mem_insert.mp hi with rfl | hi
  · rw [smul_zero, add_zero]
    exact footprint_inside h.pos h.odd'.pos h.small' hy
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hi
  exact occupied_inside h.pos h.odd'.pos h.small' ha he

theorem box_count (hu : 1 ≤ R) : ((box ⌊R⌋₊).card:ℝ) ≤ 27 * R^3 := by
  rw [show ((box ⌊R⌋₊).card:ℝ) = (2*(⌊R⌋₊:ℝ)+1)^3 from box_card_cast ⌊R⌋₊]
  exact (pow_le_pow_left₀ (by positivity : 0 ≤ 2*(⌊R⌋₊:ℝ)+1)
    (by linarith [Nat.floor_le (by linarith : 0 ≤ R)] : 2*(⌊R⌋₊:ℝ)+1 ≤ 3*R) 3).trans_eq
    (by ring)

end StressTensor.Affine.Exchange
end
