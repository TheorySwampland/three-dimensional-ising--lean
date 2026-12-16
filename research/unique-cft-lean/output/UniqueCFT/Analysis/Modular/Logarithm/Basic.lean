module

public import UniqueCFT.Analysis.Modular.Positive
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The resolvent expression for the logarithmic form of a standard
real subspace, in the bounded transform coordinate. The integral is
used with an explicit integrability hypothesis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Logarithm

open MeasureTheory Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : StandardSubspace E) (x : E)

/-- The diagonal resolvent of the modular operator. -/
def resValue (t : ℝ) : ℝ :=
  (⟪x, cfc (fun s : ℝ => s / (1 - s + t * s)) (transform S) x⟫_ℂ).re

/-- Subtract the resolvent of the identity before integrating. -/
def gap (t : ℝ) : ℝ := resValue S x t - ‖x‖ ^ 2 / (1 + t)

/-- The expected negative logarithm of the modular operator. -/
def entropy : ℝ := ∫ t in Ioi (0 : ℝ), gap S x t

end UniqueCFT.Modular.Logarithm
end
