module

public import StressTensor.Affine.Exchange.FrameBound

/-! Geometric hypotheses of the localization estimate for the boxes
used by the exchange proof. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open QFTModel.Ising3D Locality
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open IsingI.Harnack (radius_symm)

variable {y : Site} {r l : ℕ} {R : ℝ}

theorem centered_window (r : ℕ) : Window (box r) 0 r := by
  constructor
  · intro i hi
    rw [sub_zero] at hi
    exact mem_box_iff_latticeRadius_le.mpr (Nat.cast_le.mp hi)
  intro i hi
  rw [sub_zero]
  have hi' : (latticeRadius i:ℝ) ≤ r := Nat.cast_le.mpr (mem_box_iff_latticeRadius_le.mp hi)
  linarith

theorem shifted_window (hy : 4*latticeRadius y ≤ 3*l)
    (h : box r ⊆ translate y (box l)) :
    Window (translate y (box l)) 0 (max (r:ℝ) (l/4)) := by
  have hy' : 4*(latticeRadius y:ℝ) ≤ 3*(l:ℝ) := by exact_mod_cast hy
  constructor
  · intro i hi
    rw [sub_zero] at hi
    rcases le_max_iff.mp hi with hi|hi
    · exact h (mem_box_iff_latticeRadius_le.mpr (Nat.cast_le.mp hi))
    rw [mem_translate]
    exact mem_box_iff_latticeRadius_le.mpr (Nat.cast_le.mp
      (by linarith [triangle_origin i y] : (latticeRadius (i-y):ℝ) ≤ l))
  intro i hi
  have hi' : (latticeRadius (i-y):ℝ) ≤ l :=
    Nat.cast_le.mpr (mem_box_iff_latticeRadius_le.mp (mem_translate.mp hi))
  rw [sub_zero]
  linarith only [hi', hy', triangle_zero i y, le_max_right (r:ℝ) (l/4),
    Nat.cast_nonneg (α := ℝ) l]

theorem calculation_window (hR : 0 < R) (hy : y ∈ innerBox R) :
    Window (outerBox R) y (R/8) := by
  have hy' := radius_of_mem (by positivity) hy
  constructor
  · intro i hi
    exact mem_of_radius (by linarith only [triangle_zero i y, hi,hy'])
  intro i hi
  linarith only [triangle_origin i y, hy', radius_of_mem (by positivity) hi,hR]

theorem far_from_center {x : Site} {t : ℕ} (ht : (t:ℝ) ≤ r)
    (hx : 16*(r:ℝ) < (latticeRadius (x-0):ℝ)) (i : ↥(box r)) :
    3*t < latticeRadius (i.val-x) := by
  rw [sub_zero] at hx
  have hi : (latticeRadius i.val:ℝ) ≤ r := Nat.cast_le.mpr
    (mem_box_iff_latticeRadius_le.mp i.property)
  have h := triangle_zero x i.val
  rw [radius_symm] at h
  exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) r] :
    3*(t:ℝ) < latticeRadius (i.val-x))

end StressTensor.Affine.Exchange
end
