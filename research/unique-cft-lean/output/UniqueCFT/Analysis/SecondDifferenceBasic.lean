module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Centered finite differences of real-valued functions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

/-- The central second difference along a vector, divided by the squared step. -/
def secondDifference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ) (v : E) (f : E → ℝ) (x : E) : ℝ :=
  (f (x + h • v) - 2 * f x + f (x - h • v)) / h ^ 2

/-- The symmetric seven-point approximation to the three-dimensional Laplacian. -/
def diffLaplacian (h : ℝ) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, (f (x + h • Pi.single i 1) - 2 * f x + f (x - h • Pi.single i 1)) / h ^ 2

end UniqueCFT
end
