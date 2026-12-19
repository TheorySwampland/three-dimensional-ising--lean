module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Coordinate rotations of complex polarizations use exactly the real
matrix coefficients acting on each Cartesian tensor index. The invariant
form here is bilinear over the complex numbers. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open UniqueCFT.Radial

/-- Extend the physical rotation of angle `2 * t` to complex vectors. -/
def turnVec (i j : Fin 3) (t : ℝ) (z : Fin 3 → ℂ) (b : Fin 3) : ℂ :=
  ∑ a : Fin 3, z a * (planeTurn i j t (axis a) b : ℂ)

variable {i j k : Fin 3}

private theorem axis_sum (z : Fin 3 → ℂ) (b : Fin 3) :
    (∑ a, z a * (axis a b : ℂ)) = z b := by
  rw [Finset.sum_eq_single b]
  · simp
  · intro a _ hab
    rw [axis_other hab, Complex.ofReal_zero, mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem turnVec_i (h : i ≠ j) (t : ℝ) (z : Fin 3 → ℂ) :
    turnVec i j t z i = (Real.cos (2 * t) : ℂ) * z i - (Real.sin (2 * t) : ℂ) * z j := by
  simp only [turnVec, planeTurn_i h, Complex.ofReal_sub, Complex.ofReal_mul, mul_sub,
    mul_left_comm (z _), Finset.sum_sub_distrib, ← Finset.mul_sum, axis_sum]

theorem turnVec_j (h : i ≠ j) (t : ℝ) (z : Fin 3 → ℂ) :
    turnVec i j t z j = (Real.sin (2 * t) : ℂ) * z i + (Real.cos (2 * t) : ℂ) * z j := by
  simp only [turnVec, planeTurn_j h, Complex.ofReal_add, Complex.ofReal_mul, mul_add,
    mul_left_comm (z _), Finset.sum_add_distrib, ← Finset.mul_sum, axis_sum]

theorem turnVec_other (hi : k ≠ i) (hj : k ≠ j) (t : ℝ) (z : Fin 3 → ℂ) :
    turnVec i j t z k = z k := by
  simp only [turnVec, planeTurn_other hi hj, axis_sum]

private theorem circle (t : ℝ) :
    (Real.cos (2 * t) : ℂ) ^ 2 + (Real.sin (2 * t) : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.cos_sq_add_sin_sq (2 * t)

/-- Reversing the angle undoes the rotation on the full complex space. -/
theorem turnVec_neg (h : i ≠ j) (t : ℝ) (z : Fin 3 → ℂ) :
    turnVec i j (-t) (turnVec i j t z) = z := by
  funext b
  by_cases hi : b = i
  · subst b
    rw [turnVec_i h, turnVec_i h, turnVec_j h, mul_neg, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    linear_combination z i * circle t
  by_cases hj : b = j
  · subst b
    rw [turnVec_j h, turnVec_i h, turnVec_j h, mul_neg, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    linear_combination z j * circle t
  rw [turnVec_other hi hj, turnVec_other hi hj]

/-- The null condition uses the sum of squares without complex conjugation. -/
theorem turnVec_square (h : i ≠ j) (t : ℝ) (z : Fin 3 → ℂ) :
    (∑ b, turnVec i j t z b * turnVec i j t z b) = ∑ b, z b * z b := by
  let d (b : Fin 3) := turnVec i j t z b * turnVec i j t z b - z b * z b
  have hd : d i + d j = 0 := by
    simp only [d, turnVec_i h, turnVec_j h]
    linear_combination (z i ^ 2 + z j ^ 2) * circle t
  have he (b : Fin 3) : d b = (if b = i then d i else 0) + (if b = j then d j else 0) := by
    by_cases hi : b = i
    · subst b
      simp [h]
    by_cases hj : b = j
    · subst b
      simp [h.symm]
    simp [hi, hj, d, turnVec_other hi hj]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  change (∑ b, d b) = 0
  exact (Finset.sum_congr rfl (fun b _ => he b)).trans (by
    rw [Finset.sum_add_distrib, Fintype.sum_ite_eq', Fintype.sum_ite_eq', hd])

end StressTensor.IsingIII.EvenCurrent
end
