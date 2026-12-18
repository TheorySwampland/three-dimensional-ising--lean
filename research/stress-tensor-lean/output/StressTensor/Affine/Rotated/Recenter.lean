module

public import StressTensor.Affine.Rotated.Model
public import StressTensor.Affine.Exchange.FrameBound
public import StressTensor.Affine.Exchange.Aggregate

/-! Localize a rotated row after shifting the column center to zero.
The same localized domain is used on every offset in the column. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated.Frame

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open UniqueCFT.Sharp (amplitude)
open UniqueCFT.Report.Response (size)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate)
open Exchange

variable {s b k : ℕ} (f : Rotated.Frame s) {x y : Site}
    {ν : CriticalState} {A : Tensor} {B R c : ℝ}

private theorem loss (a : Radius b R s k c) (hr : 0 < R)
    {W : ℝ} (hB : 0 ≤ B) (hw : ((4*k:ℕ):ℝ)^12 * W ≤ B) :
    W ≤ B * (c⁻¹)^10 * ((s:ℝ)/R)^10 := by
  have hc := a.positive
  have hk := a.count
  have hn : 1 ≤ ((4*k:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ 4*k)
  have hu : 1/((4*k:ℕ):ℝ) ≤ c⁻¹*((s:ℝ)/R) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ← div_eq_inv_mul]
    field_simp
    linarith only [a.distant, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg s)]
  calc
    W ≤ B / ((4*k:ℕ):ℝ)^12 := (le_div_iff₀' (by positivity)).mpr hw
    _ ≤ B / ((4*k:ℕ):ℝ)^10 := by gcongr; norm_num
    _ = B * (1/((4*k:ℕ):ℝ))^10 := by rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
    _ ≤ B * (c⁻¹*((s:ℝ)/R))^10 := by gcongr
    _ = _ := by rw [mul_pow, mul_assoc]

abbrev Decay (ν : CriticalState) (A : Tensor) (B : ℝ) :=
  RowDecay ν s B (fun D => f.row ν D (amplitude ν s) A)

theorem recenter (hd : f.Decay ν A B) (h : Widths R s s)
    (a : Radius b R s k c) (hy : y ∈ core R) (hf : latticeRadius (x-y) ≤ k*s) :
    size ν (f.cross ν (outerBox R) (amplitude ν s) x y (velocity A y) -
        shiftReading y (f.row ν (box (4*k*s)) (amplitude ν s) A (x-y))) ≤
      B * (c⁻¹)^10 * ((s:ℝ)/R)^10 := by
  rw [f.cross_recenter]
  have h₁ := f.cross_local ν (translate (-y) (outerBox R)) (amplitude ν s) (x-y) 0 (velocity A 0)
  have h₂ := f.cross_local ν (box (4*k*s)) (amplitude ν s) (x-y) 0 (velocity A 0)
  exact (size_shift_difference ν _ h₁ h₂ y).trans_le <|
    loss a h.pos hd.nonneg <| hd.shrink (4*k) (by have := a.count; omega) (x-y)
      (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hf) (-y) ⌊R/4⌋₊
      (h.core_inside hy) (a.fits h.pos hy)

variable (ν A x y) (ρ : RealTest) (R : ℝ) {G : Reading} {T : Finset Site}

theorem term_pair (hg : SpinLocal T G) :
    f.term ν A ρ R G x y =
      Exchange.weight ρ R x * pairing ν
        (f.cross ν (outerBox R) (amplitude ν s) x y (velocity A x)) G -
      Exchange.weight ρ R y * pairing ν
        (f.cross ν (outerBox R) (amplitude ν s) x y (velocity A y)) G := by
  rw [term, discrepancy, map_sub,
    pairing_sub ν (f.cross_local _ _ _ _ _ _) (f.cross_local _ _ _ _ _ _) hg,
    motion, motion, map_smul, map_smul, pairing_smul, pairing_smul]

theorem term_split (hg : SpinLocal T G) :
    f.term ν A ρ R G x y =
      (Exchange.weight ρ R x - Exchange.weight ρ R y) *
        pairing ν (f.cross ν (outerBox R) (amplitude ν s) x y (velocity A y)) G +
      Exchange.weight ρ R x *
        pairing ν (f.cross ν (outerBox R) (amplitude ν s) x y (fun _ => velocity A x y)) G := by
  rw [term, discrepancy, motion_split, map_add,
    pairing_add ν (f.cross_local _ _ _ _ _ _) (f.cross_local _ _ _ _ _ _) hg,
    map_smul, map_smul, pairing_smul, pairing_smul]

end StressTensor.Affine.Rotated.Frame
end
