module

public import UniqueCFT.Geometry.RayCut.Region
public import UniqueCFT.Geometry.RayCut.Disk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At the extreme speed a moved disk is a null shear about the apex.
The union of these disks fills exactly the open cut tube. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RayCut

open Wedge Pulse Set

variable {R : ℝ} {p : Point}

/-- Convert centered pulse coordinates (q,x,u) to cut coordinates:
s = R + u and v = R - q, with apex at q = 2R. -/
def place (R : ℝ) (p : Point) : Point := (R - p.2.2, p.2.1, R - p.1)

@[simp] theorem place_twice (R : ℝ) (p : Point) : place R (place R p) = p := by
  simp [place]

@[fun_prop] theorem continuous_place (R : ℝ) : Continuous (place R) := by
  unfold place
  fun_prop

theorem place_spacelike (R : ℝ) (p q : Point) :
    spacelike (place R p) (place R q) ↔ spacelike p q := by
  unfold spacelike place
  dsimp only
  ring_nf

/-- The real parameter is the transverse displacement before rescaling. -/
def sweep (R t : ℝ) (p : Point) : Point :=
  place R (move t (t / R) (t ^ 2 / R) p)

theorem sweep_depth (R t : ℝ) (p : Point) :
    depth (2 * R) (sweep R t p) = R + p.2.2 := by
  change 2 * R - (R - p.2.2) = _
  ring

theorem sweep_height (hR : 0 < R) (t : ℝ) (hp : 0 < R + p.2.2) :
    height (2 * R) (sweep R t p) = R - p.1 - p.2.1 ^ 2 / (R + p.2.2) := by
  rw [height, sweep_depth]
  simp only [sweep, place, move]
  field_simp
  ring

theorem sweep_mem (hR : 0 < R) (t : ℝ) (hp : p ∈ disk R) :
    sweep R t p ∈ tube (2 * R) (2 * R) (2 * R) := by
  obtain ⟨h, h₁, h₂⟩ := (mem_disk hR).mp hp
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  have hs : 0 < R + p.2.2 := by linarith
  have hh : 0 ≤ p.2.1 ^ 2 / (R + p.2.2) := div_nonneg (sq_nonneg _) hs.le
  have hq : 0 < R + p.1 :=
    pos_of_mul_pos_left ((sq_nonneg _).trans_lt h₂) (sub_nonneg.mpr hu.le)
  have hx := (div_lt_iff₀ hs).mpr h₁
  rw [tube, mem_ofPred_eq, sweep_depth, sweep_height hR t hs]
  exact ⟨hs, by linarith, by linarith, by linarith⟩

/-- Every tube point comes from a point on the longitudinal axis
of one of the moving disks. -/
theorem exists_sweep (hR : 0 < R) (hp : p ∈ tube (2 * R) (2 * R) (2 * R)) :
    ∃ (t : ℝ) (x : Point), x ∈ disk R ∧ sweep R t x = p := by
  let s := depth (2 * R) p
  let v := height (2 * R) p
  obtain ⟨hs, hS, hv, hV⟩ : 0 < s ∧ s < 2 * R ∧ 0 < v ∧ v < 2 * R := hp
  refine ⟨R * p.2.1 / s, (R - v, 0, s - R), (mem_disk hR).mpr ?_, ?_⟩
  · dsimp only
    rw [sub_sub_cancel, add_sub_cancel, zero_pow (by decide), abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, mul_pos hv hs, mul_pos (by linarith) (by linarith)⟩
  · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [sweep, place, move]
    · change R - (2 * R - p.1 - R) = _
      ring
    · field_simp
      ring
    · change R - (R - (p.2.2 - p.2.1 ^ 2 / s) - _ - _ - _) = _
      field_simp
      ring

theorem union_sweep (hR : 0 < R) :
    (⋃ t, sweep R t '' disk R) = tube (2 * R) (2 * R) (2 * R) := by
  ext p
  simp only [mem_iUnion, mem_image]
  exact ⟨fun ⟨t, _, h, he⟩ => he ▸ sweep_mem hR t h, exists_sweep hR⟩

end UniqueCFT.Geometry.RayCut
end
