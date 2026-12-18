module

public import StressTensor.Local.Activate.Level
public import StressTensor.Affine.Readout
import IsingI.Harnack.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A screening annulus within the observation box, uniform over all
the cell centres in the inner box. Its radius stays comparable to R. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Activate

open QFTModel.Ising3D StressTensor.Affine
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open IsingI.Harnack (radius_triangle radius_symm)

def width (R : ℝ) := ⌊R/64⌋₊
def reach (R : ℝ) := 8 * width R

variable {r c R M L : ℝ} {s t : ℕ} {y i j : Site}

theorem widths (h : Admissible r c R s t M L) (hr : 1 ≤ r) :
    1 ≤ (s:ℝ) ∧ t ≤ width R ∧ (t:ℝ) ≤ R ∧
      R ≤ 16*(reach R:ℝ) ∧ (reach R:ℝ) ≤ R/8 := by
  have hs := hr.trans h.large
  have ht := hs.trans h.ordered
  have ht' : (t:ℝ) ≤ R/64 := by
    linarith only [h.fits', mul_le_mul_of_nonneg_left h.cutoff' (Nat.cast_nonneg (α := ℝ) t)]
  have hd : t ≤ width R := Nat.le_floor ht'
  have hd' : (t:ℝ) ≤ width R := by exact_mod_cast hd
  have hb : R/64 < (width R:ℝ)+1 := Nat.lt_floor_add_one _
  have ha : (width R:ℝ) ≤ R/64 := Nat.floor_le (by linarith [h.radius] : 0 ≤ R/64)
  refine ⟨hs, hd, by linarith [h.radius], ?_, ?_⟩ <;>
    rw [reach, Nat.cast_mul, Nat.cast_ofNat] <;> linarith

theorem triangle (i y j : Site) :
    (latticeRadius (i-j):ℝ) ≤ (latticeRadius (i-y):ℝ) + latticeRadius (y-j) := by
  exact_mod_cast radius_triangle i y j

theorem inner (hR : 0 ≤ R) (hy : y ∈ innerBox R) : (latticeRadius y:ℝ) ≤ R/8 := by
  exact (Nat.cast_le.mpr (mem_box_iff_latticeRadius_le.mp hy)).trans (Nat.floor_le (by positivity))

theorem outer (hR : 0 ≤ R) (hi : i ∈ outerBox R) : (latticeRadius i:ℝ) ≤ R/4 := by
  exact (Nat.cast_le.mpr (mem_box_iff_latticeRadius_le.mp hi)).trans (Nat.floor_le (by positivity))

theorem width_outer (hR : 0 ≤ R) : width R ≤ ⌊R/4⌋₊ :=
  Nat.floor_mono (by linarith : R/64 ≤ R/4)

theorem near_mem (hR : 0 ≤ R) (hy : y ∈ innerBox R)
    (hr : (reach R:ℝ) ≤ R/8) (hi : latticeRadius (i-y) ≤ reach R) :
    i ∈ outerBox R := by
  have ht := triangle i y 0
  rw [sub_zero, sub_zero] at ht
  have hi' : (latticeRadius (i-y):ℝ) ≤ reach R := by exact_mod_cast hi
  exact mem_box_iff_latticeRadius_le.mpr (Nat.le_floor (by linarith [inner hR hy]))

theorem far (hR : 0 ≤ R) (hy : y ∈ innerBox R) (hr : (reach R:ℝ) ≤ R/8)
    (hi : R/2 < (latticeRadius i:ℝ)) : reach R ≤ latticeRadius (i-y) := by
  have ht := triangle i y 0
  rw [sub_zero, sub_zero] at ht
  exact (Nat.cast_le (α := ℝ)).mp (by linarith [inner hR hy])

theorem apart (hR : 0 ≤ R) (hi : i ∈ outerBox R) (hj : R/2 < (latticeRadius j:ℝ)) :
    ⌊R/4⌋₊ ≤ latticeRadius (j-i) := by
  have ht := triangle j i 0
  rw [sub_zero, sub_zero] at ht
  exact Nat.le_of_lt ((Nat.floor_lt (by positivity : 0 ≤ R/4)).mpr (by linarith [outer hR hi]))

theorem recenter (hR : 0 ≤ R) (hy : y ∈ innerBox R) (hi : i ∈ outerBox R) :
    (latticeRadius (i-y):ℝ) ≤ R := by
  have ht := triangle i 0 y
  rw [sub_zero, radius_symm 0 y, sub_zero] at ht
  linarith [inner hR hy, outer hR hi]

end StressTensor.Local.Activate
end
