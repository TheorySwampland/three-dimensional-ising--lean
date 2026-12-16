module

public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-! A splitting for the linearized block transformation. A single
sufficiently large iterate works for the two contracting directions.
The norm is the original norm on the space of perturbations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Scaling

open Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Split (A : E →L[ℝ] E) where
  stable : E →L[ℝ] E
  center : E →L[ℝ] E
  unstable : E →L[ℝ] E
  sum : ∀ x, stable x + center x + unstable x = x
  stable_comm : ∀ x, stable (A x) = A (stable x)
  center_comm : ∀ x, center (A x) = A (center x)
  unstable_comm : ∀ x, unstable (A x) = A (unstable x)
  stable_id : ∀ x, stable (stable x) = stable x
  center_id : ∀ x, center (center x) = center x
  unstable_id : ∀ x, unstable (unstable x) = unstable x
  stable_center : ∀ x, stable (center x) = 0
  stable_unstable : ∀ x, stable (unstable x) = 0
  center_stable : ∀ x, center (stable x) = 0
  center_unstable : ∀ x, center (unstable x) = 0
  unstable_stable : ∀ x, unstable (stable x) = 0
  unstable_center : ∀ x, unstable (center x) = 0
  finite : FiniteDimensional ℝ center.range
  fixed : ∀ x, A (center x) = center x
  contraction : ∀ᶠ n : ℕ in atTop, ∀ x,
    ‖(A^n) (stable x)‖ ≤ 1/2*‖stable x‖ ∧
    ‖unstable x‖ ≤ 1/2*‖(A^n) (unstable x)‖

end UniqueCFT.Scaling
end
