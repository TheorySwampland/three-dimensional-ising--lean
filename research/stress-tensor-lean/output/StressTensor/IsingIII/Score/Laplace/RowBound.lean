module

public import StressTensor.IsingIII.Score.Family.Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A symmetric matrix with bounded absolute row sums controls the
second moment of every linear combination, without a factor depending
on the size of the family. -/

@[expose] public section
namespace StressTensor.IsingIII.Score

open MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} {m : ℕ}
    {X : Fin m → Ω → ℝ} {B : ℝ}

/-- The row estimate for the second moment matrix on a real probability space. -/
theorem RowBound.square (hr : RowBound ρ X B)
    (hi : ∀ i j, Integrable (fun ω => X i ω * X j ω) ρ) (u : Fin m → ℝ) :
    (∫ ω, (∑ i, u i * X i ω) ^ 2 ∂ρ) ≤ B * ∑ i, u i ^ 2 := by
  let A (i j : Fin m) := ∫ ω, X i ω * X j ω ∂ρ
  have hA (i j : Fin m) : A j i = A i j :=
    integral_congr_ae (.of_forall fun ω => mul_comm (X j ω) (X i ω))
  have he (ω : Ω) : (∑ i, u i * X i ω) ^ 2 =
      ∑ i, ∑ j, (u i * u j) * (X i ω * X j ω) := by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      mul_mul_mul_comm _ _ _ _
  have hm : (∫ ω, (∑ i, u i * X i ω) ^ 2 ∂ρ) = ∑ i, ∑ j, u i * u j * A i j := by
    simp only [he]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => (hi i j).const_mul _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => (hi i j).const_mul _)]
    simp only [A, integral_const_mul]
  let D (i j : Fin m) := u i ^ 2 * |A i j|
  have hd : ∑ i, ∑ j, D i j ≤ B * ∑ i, u i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold D
    rw [← Finset.mul_sum, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hr i) (sq_nonneg _)
  have hd' : ∑ i, ∑ j, D j i ≤ B * ∑ i, u i ^ 2 := by
    rw [Finset.sum_comm]
    exact hd
  have hb : 2 * (∑ i, ∑ j, u i * u j * A i j) ≤ ∑ i, ∑ j, (D i j + D j i) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two).trans ?_
    rw [abs_mul, abs_mul]
    have hsq := mul_le_mul_of_nonneg_right (two_mul_le_add_sq |u i| |u j|) (abs_nonneg (A i j))
    rw [sq_abs, sq_abs] at hsq
    simp only [D, hA i j]
    linarith only [hsq]
  simp only [Finset.sum_add_distrib] at hb
  rw [hm]
  linarith only [hb, hd, hd']

end StressTensor.IsingIII.Score
