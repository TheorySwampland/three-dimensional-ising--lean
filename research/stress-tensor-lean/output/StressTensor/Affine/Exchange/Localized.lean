module

public import StressTensor.Affine.Exchange.Radius
public import StressTensor.Affine.Exchange.Shift

/-! Quantitative interface to localization. A single pair of fixed
powers suffices for the finite-window estimate. The separation fraction
is chosen after the critical state's mirror constant. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open UniqueCFT.Report.Response (size)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate)

def Localized (ν : CriticalState) (A : Tensor) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ B r e : ℝ, 0 ≤ B ∧ 0 < e ∧
    ∀ R s t M L, Admissible r e R s t M L →
      Decay ν A s t B ∧ Distant ν A R s t c B

variable {ν : CriticalState} {A : Tensor} {b s t k : ℕ} {R c B : ℝ} {x y : Site}

private theorem scale_loss (a : Radius b R t k c) (hr : 0 < R)
    {W : ℝ} (hB : 0 ≤ B) (hw : ((4*k:ℕ):ℝ)^12 * W ≤ B) :
    W ≤ B * (c⁻¹)^10 * ((t:ℝ)/R)^10 := by
  have hc := a.positive
  have hk := a.count
  have hn : 1 ≤ ((4*k:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ 4*k)
  have hu : 1/((4*k:ℕ):ℝ) ≤ c⁻¹*((t:ℝ)/R) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ← div_eq_inv_mul]
    field_simp
    linarith only [a.distant, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg t)]
  calc
    W ≤ B / ((4*k:ℕ):ℝ)^12 := (le_div_iff₀' (by positivity)).mpr hw
    _ ≤ B / ((4*k:ℕ):ℝ)^10 := by
      gcongr
      norm_num
    _ = B * (1/((4*k:ℕ):ℝ))^10 := by rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
    _ ≤ B * (c⁻¹*((t:ℝ)/R))^10 := by gcongr
    _ = _ := by rw [mul_pow, mul_assoc]

theorem Decay.recenter (hd : Decay ν A s t B) (h : Widths R s t)
    (a : Radius b R t k c) (m : Mode) (hy : y ∈ core R)
    (hx : x ∈ m.rows (outerBox R) s t y) (hf : latticeRadius (x-y) ≤ k*t) :
    size ν (mixed ν m (outerBox R) s t x y (velocity A y) -
        shiftReading y (entry ν m (box (4*k*t)) s t A (x-y))) ≤
      B * (c⁻¹)^10 * ((t:ℝ)/R)^10 := by
  rw [mixed_recenter]
  have h1 : SpinLocal (translate (-y) (outerBox R))
      (entry ν m (translate (-y) (outerBox R)) s t A (x-y)) := mixed_local _ _ _ _ _ _ _ _
  have h2 : SpinLocal (box (4*k*t)) (entry ν m (box (4*k*t)) s t A (x-y)) :=
    mixed_local _ _ _ _ _ _ _ _
  rw [size_shift_difference ν _ h1 h2]
  apply scale_loss a h.pos hd.nonneg
  obtain ⟨i,hi⟩ := rows_divisible m hx
  have hu : 4*latticeRadius (m.step t • i) ≤ 4*k*t := by
    rw [hi, mul_assoc]
    exact Nat.mul_le_mul_left _ hf
  have he := hd.shrink m (4*k) (by have := a.count; omega) i hu (-y) ⌊R/4⌋₊
    (h.core_inside hy) (a.fits h.pos hy)
  rw [hi] at he
  exact he

end StressTensor.Affine.Exchange
end
