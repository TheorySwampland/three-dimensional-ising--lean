module

public import StressTensor.Local.Cell

/-! Exact row and column identities for the two independent orders of
report revelation. The same pair of masks is used in each mixed difference.
The weighted identity retains the column term for the change of precision. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open UniqueCFT.Observation Finset
open scoped NNRat

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Type*} [AddCommGroup A] [Module ℚ≥0 A]

omit [DecidableEq κ] in
theorem sum_average_family (L : Finset ι → κ → A) (i : ι) :
    ∑ j, averageIncrement (fun P => L P j) i =
      averageIncrement (fun P => ∑ j, L P j) i := by
  unfold averageIncrement
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun π _ => ?_
  simp only [cellIncrement, Finset.sum_sub_distrib]

/-- Mixed difference averaged over two independent orders. -/
def doubleIncrement (L : Finset ι → Finset κ → A) (i : ι) (j : κ) : A :=
  averageIncrement (fun P => averageIncrement (L P) j) i

variable (L : Finset ι → Finset κ → A)

/-- Reversing the order of the two averages does not change the cell pair. -/
theorem double_swap (i : ι) (j : κ) :
    doubleIncrement L i j = doubleIncrement (fun Q P => L P Q) j i := by
  unfold doubleIncrement averageIncrement cellIncrement
  simp only [← Finset.expect_sub_distrib]
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun _ _ => Finset.expect_congr rfl fun _ _ =>
    sub_sub_sub_comm _ _ _ _

theorem sum_double_row (i : ι) :
    ∑ j, doubleIncrement L i j =
      averageIncrement (fun P => L P univ) i - averageIncrement (fun P => L P ∅) i := by
  unfold doubleIncrement
  rw [sum_average_family]
  simp only [sum_averageIncrement]
  exact averageIncrement_sub (fun P => L P univ) (fun P => L P ∅) i

theorem sum_double_column (j : κ) :
    ∑ i, doubleIncrement L i j = averageIncrement (L univ) j - averageIncrement (L ∅) j :=
  sum_averageIncrement _

theorem average_constant (a : A) (i : ι) :
    averageIncrement (fun _ => a) i = 0 := by
  simp only [averageIncrement, cellIncrement, sub_self, Finset.expect, sum_const_zero, smul_zero]

section Linear
variable {H B : Type*} [AddCommGroup H] [Module ℝ H] [AddCommGroup B] [Module ℝ B] [Module ℚ≥0 (H →ₗ[ℝ] B)]
    (D : Finset ι → Finset κ → H →ₗ[ℝ] B)

/-- The two terms on the left are the changes seen by the row tests
and by the column tests, respectively. -/
theorem weighted_exchange (X : ι → H) (Y : κ → H) :
    (∑ i, (averageIncrement (fun P => D P univ) i -
      averageIncrement (fun P => D P ∅) i) (X i)) -
    (∑ j, (averageIncrement (D univ) j - averageIncrement (D ∅) j) (Y j)) =
      ∑ j, ∑ i, doubleIncrement D i j (X i - Y j) := by
  simp only [← sum_double_row D, ← sum_double_column D, LinearMap.sum_apply, map_sub,
    Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

/-- For a change of grid, an empty mask in either variable leaves the
same pure noise. The column term is the second grid's readout. -/
theorem exchange_grid (X : ι → H) (Y : κ → H) (hp : ∀ P, D P ∅ = D ∅ ∅)
    (hq : ∀ Q, D ∅ Q = D ∅ ∅) :
    (∑ i, averageIncrement (fun P => D P univ) i (X i)) -
      (∑ j, averageIncrement (D univ) j (Y j)) =
        ∑ j, ∑ i, doubleIncrement D i j (X i - Y j) := by
  have h₁ (i : ι) : averageIncrement (fun P => D P ∅) i = 0 := by
    rw [show (fun P => D P ∅) = (fun _ => D ∅ ∅) from funext hp, average_constant]
  have h₂ (j : κ) : averageIncrement (D ∅) j = 0 := by
    rw [show D ∅ = (fun _ => D ∅ ∅) from funext hq, average_constant]
  simpa only [h₁, h₂, sub_zero] using weighted_exchange D X Y

/-- For a precision increase, the column update vanishes when the
test is already measurable before the extra channel is read. -/
theorem exchange_precision (X : ι → H) (Y : κ → H)
    (hc : ∀ j, averageIncrement (D univ) j (Y j) = averageIncrement (D ∅) j (Y j)) :
    (∑ i, averageIncrement (fun P => D P univ) i (X i)) -
      (∑ i, averageIncrement (fun P => D P ∅) i (X i)) =
        ∑ j, ∑ i, doubleIncrement D i j (X i - Y j) := by
  rw [← weighted_exchange]
  simp only [LinearMap.sub_apply, hc, sub_self, sum_const_zero, sub_zero,
    sum_sub_distrib]

end Linear
end StressTensor.Local
end
