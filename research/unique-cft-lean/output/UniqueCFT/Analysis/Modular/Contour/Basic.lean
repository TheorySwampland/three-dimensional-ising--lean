module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! The real modular kernel and the Gaussian data on the edges
of the strip of half-width π. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.Modular.Contour

open Complex

/-- The real kernel, written with a single exponential denominator. -/
def k (x : ℝ) : ℝ := Real.exp (x / 2) / (1 + Real.exp x)

/-- The Gaussian with complex linear exponent. -/
def phi (z v : ℂ) : ℂ := Complex.exp (-(v ^ 2) - z * v)

/-- The sum of both boundary traces, with the normalization of Cauchy's formula. -/
def weight (z : ℂ) (u : ℝ) : ℂ :=
  (phi z (u + Real.pi * I) + phi z (u - Real.pi * I)) / (2 * Real.pi)

end UniqueCFT.Modular.Contour
end
