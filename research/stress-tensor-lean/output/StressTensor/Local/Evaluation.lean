module

public import StressTensor.Local.Exchange

/-! Evaluate the matrix argument before or after averaging over the
two reveal orders. The identities also hold as identities of functions
on the spin state space. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open UniqueCFT.Observation Finset
open scoped NNRat

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {H B : Type*} [AddCommGroup H] [Module ℝ H] [AddCommGroup B] [Module ℝ B]
    [Module ℚ≥0 B] [SMulCommClass ℝ ℚ≥0 B]

theorem average_apply (D : Finset ι → H →ₗ[ℝ] B) (i : ι) (x : H) :
    averageIncrement D i x = averageIncrement (fun P => D P x) i := by
  simp only [averageIncrement, expect, LinearMap.smul_apply, LinearMap.sum_apply,
    cellIncrement, LinearMap.sub_apply]

theorem double_apply (D : Finset ι → Finset κ → H →ₗ[ℝ] B) (i : ι) (j : κ) (x : H) :
    doubleIncrement D i j x = doubleIncrement (fun P Q => D P Q x) i j := by
  simp only [doubleIncrement, average_apply]

theorem exchange_reading (D : Finset ι → Finset κ → H →ₗ[ℝ] B)
    (X : ι → H) (Y : κ → H) :
    (∑ i, (averageIncrement (fun P => D P univ (X i)) i -
      averageIncrement (fun P => D P ∅ (X i)) i)) -
    (∑ j, (averageIncrement (fun Q => D univ Q (Y j)) j -
      averageIncrement (fun Q => D ∅ Q (Y j)) j)) =
      ∑ j, ∑ i, doubleIncrement (fun P Q => D P Q (X i - Y j)) i j := by
  simpa only [LinearMap.sub_apply, average_apply, double_apply] using weighted_exchange D X Y

theorem real_average (D : Finset ι → H →ₗ[ℝ] ℝ) (i : ι) (x : H) :
    averageIncrement D i x = averageIncrement (fun P => D P x) i :=
  average_apply D i x

theorem function_average {X : Type*} (D : Finset ι → H →ₗ[ℝ] X → ℝ) (i : ι) (x : H) :
    averageIncrement D i x = averageIncrement (fun P => D P x) i :=
  average_apply D i x

end StressTensor.Local
end
