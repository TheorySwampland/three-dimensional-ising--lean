module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! Positive reflection kernels on a half-space with two transverse coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

/-- Pointwise reflection positivity on the Euclidean half-space.
The real and imaginary parts of z are the two spatial coordinates. -/
def RadialRP (K : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (t : Fin n → ℝ) (z : Fin n → ℂ) (a : Fin n → ℝ),
    (∀ i, 0 < t i) →
      0 ≤ ∑ i, ∑ j, a i * a j * K (Real.sqrt ((t i + t j)^2 + ‖z i - z j‖^2))

/-- A Hankel kernel is positive when all its finite real quadratic forms
at strictly positive times are nonnegative. -/
def HankelPositive (F : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (t : Fin n → ℝ) (a : Fin n → ℝ),
    (∀ i, 0 < t i) → 0 ≤ ∑ i, ∑ j, a i * a j * F (t i + t j)

end UniqueCFT
end
