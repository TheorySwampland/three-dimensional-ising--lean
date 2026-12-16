module

public import UniqueCFT.Entropy.SSA.Variation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The finite-dimensional Kosaki variational formula over real matrices.
The entropy integral is used under a support hypothesis, so it is finite.
It is not an extended-real convention for incompatible supports. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Matrix MeasureTheory

variable {ι : Type*} [Fintype ι]

/-- The quadratic test with positive parameter t. -/
def objective (ρ χ : Matrix ι ι ℝ) (t : ℝ) (X : Matrix ι ι ℝ) : ℝ :=
  2 * (ρ * X).trace - (t * (ρ * (Xᵀ * X)).trace + (χ * (X * Xᵀ)).trace)

/-- The optimal test value at one parameter. -/
def value (ρ χ : Matrix ι ι ℝ) (t : ℝ) : ℝ :=
  ⨆ X, objective ρ χ t X

/-- Relative entropy for a trace-one first argument with compatible support. -/
def relativeEntropy (ρ χ : Matrix ι ι ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), value ρ χ t - 1 / (1 + t)

end UniqueCFT.Entropy.Kosaki
end
