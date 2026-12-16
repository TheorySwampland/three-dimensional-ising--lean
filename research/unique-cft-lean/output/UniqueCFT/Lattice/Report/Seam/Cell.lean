module

public import UniqueCFT.Lattice.Report.Seam.Cover
import IsingI.Harnack.Cut
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Half-open lattice cells indexed by their coarse centers. The half-open
convention assigns sites on a joint face to exactly one cell. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Seam

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius mem_box_iff_latticeRadius_le box_card_cast)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open IsingI.Harnack (coord_bound radius_symm radius_triangle)

/-- All coarse centers at distance two. -/
def ring : Finset Site := box 2 \ box 1

variable {D : ℕ} {x z w : Site} {a V : ℝ}

@[simp] theorem mem_ring : z ∈ ring ↔ latticeRadius z = 2 := by
  change z ∈ (ConstructiveQFT.Model.Ising3D.ScalingLimit.box 2 \
    ConstructiveQFT.Model.Ising3D.ScalingLimit.box 1) ↔ _
  rw [Finset.mem_sdiff, mem_box_iff_latticeRadius_le, mem_box_iff_latticeRadius_le]
  omega

@[simp] theorem ring_card : ring.card = 98 := by
  have hs : box 1 ⊆ box 2 := fun _ hx => mem_box_iff_latticeRadius_le.mpr
    ((mem_box_iff_latticeRadius_le.mp hx).trans (by decide))
  have h₁ : (box 1).card = 27 := by
    have h : ((box 1).card : ℝ) = 27 := (box_card_cast 1).trans (by norm_num)
    exact_mod_cast h
  have h₂ : (box 2).card = 125 := by
    have h : ((box 2).card : ℝ) = 125 := (box_card_cast 2).trans (by norm_num)
    exact_mod_cast h
  rw [ring, Finset.card_sdiff_of_subset hs, h₁, h₂]

def cell (D : ℕ) (z : Site) : Finset Site :=
  translate (D • z) ((box D).filter fun y =>
    ∀ i, -(D : ℤ) ≤ 2*y i ∧ 2*y i < (D : ℤ))

theorem mem_cell : x ∈ cell D z ↔
    ∀ i, -(D : ℤ) ≤ 2*(x - D • z) i ∧ 2*(x - D • z) i < (D : ℤ) := by
  rw [cell, mem_translate, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨mem_box_iff_latticeRadius_le.mpr ?_,h⟩⟩
  refine Finset.sup_le fun i _ => ?_
  have := h i
  omega

theorem cell_disjoint (D : ℕ) (h : z ≠ w) : Disjoint (cell D z) (cell D w) := by
  apply Finset.disjoint_left.mpr
  intro y hy hz
  apply h
  funext i
  have hi := mem_cell.mp hy i
  have hj := mem_cell.mp hz i
  simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul D (z i), nsmul_eq_mul D (w i)] at hi hj
  rcases lt_trichotomy (z i) (w i) with he | he | he
  · have hmul := mul_le_mul_of_nonneg_left (show z i + 1 ≤ w i by omega) (Int.natCast_nonneg D)
    rw [mul_add, mul_one] at hmul
    omega
  · exact he
  · have hmul := mul_le_mul_of_nonneg_left (show w i + 1 ≤ z i by omega) (Int.natCast_nonneg D)
    rw [mul_add, mul_one] at hmul
    omega

theorem exists_cell (hD : 0 < D) (x : Site) : ∃ z, x ∈ cell D z := by
  refine ⟨fun i => (2*x i + D) / (2*D : ℤ), mem_cell.mpr ?_⟩
  intro i
  let t := 2*x i + (D : ℤ)
  let d := 2*(D : ℤ)
  have hd : 0 < d := by unfold d; positivity
  have hlo := Int.emod_nonneg t hd.ne'
  have hhi := Int.emod_lt_of_pos t hd
  rw [Int.emod_def] at hlo hhi
  change -(D : ℤ) ≤ 2*(x i - D • (t/d)) ∧ 2*(x i - D • (t/d)) < (D : ℤ)
  rw [nsmul_eq_mul, mul_sub, ← mul_assoc]
  dsimp only [t,d] at *
  omega

theorem core_subset_cell (ha : 0 < a) (hd : a * (D : ℝ) = 1)
    (hv : 0 < V) (hV : V < 1/2) (z : Site) :
    translate (D • z) (Annulus.core V a) ⊆ cell D z := by
  intro x hx
  have h := (Annulus.mem_core_iff ha hv).mp (mem_translate.mp hx)
  rw [Annulus.physical_norm ha] at h
  have he : 2 * latticeRadius (x - D • z) < D := by
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_mul, Nat.cast_ofNat]
    apply (mul_lt_mul_iff_right₀ ha).mp
    linarith only [h,hd,hV]
  refine mem_cell.mpr fun i => ?_
  have := coord_bound (x - D • z) i
  omega

theorem cell_radius (h : x ∈ cell D z) : 2*latticeRadius (x - D • z) ≤ D := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun j => ((x - D • z) j).natAbs)
  rw [latticeRadius, hi]
  have := mem_cell.mp h i
  omega

theorem radius_mul (D : ℕ) (z : Site) : latticeRadius (D • z) = D * latticeRadius z := by
  have he (i : Fin 3) : ((D • z) i).natAbs = D * (z i).natAbs := by
    rw [Pi.smul_apply, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  apply le_antisymm
  · exact Finset.sup_le fun i _ => (he i).trans_le (Nat.mul_le_mul_left _ (coord_bound z i))
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun j => (z j).natAbs)
  rw [show latticeRadius z = _ from hi, ← he i]
  exact coord_bound _ _

theorem cell_bounds (h : x ∈ cell D z) :
    2*latticeRadius x ≤ 2*(D*latticeRadius z) + D ∧
    2*(D*latticeRadius z) ≤ 2*latticeRadius x + D := by
  have hx := radius_triangle x (D • z) 0
  have hz := radius_triangle (D • z) x 0
  rw [radius_symm (D • z) x] at hz
  rw [sub_zero,sub_zero,radius_mul] at hx hz
  have := cell_radius h
  omega

theorem cell_inner (hz : latticeRadius z ≤ 1) (hx : x ∈ cell D z) :
    2*latticeRadius x ≤ 3*D := by
  have hh := Nat.mul_le_mul_left D hz
  rw [mul_one] at hh
  have := (cell_bounds hx).1
  omega

theorem cell_outer (hz : 3 ≤ latticeRadius z) (hx : x ∈ cell D z) :
    5*D ≤ 2*latticeRadius x := by
  have hh := Nat.mul_le_mul_left D hz
  rw [mul_comm D 3] at hh
  have := (cell_bounds hx).2
  omega

theorem cell_ring (hz : latticeRadius z = 2) (hx : x ∈ cell D z) :
    3*D ≤ 2*latticeRadius x ∧ 2*latticeRadius x ≤ 5*D := by
  have h := cell_bounds hx
  rw [hz, mul_comm D 2] at h
  omega

end UniqueCFT.Report.Seam
end
