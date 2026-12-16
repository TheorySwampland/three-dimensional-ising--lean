module

public import UniqueCFT.Analysis.PositiveKernel

/-! Real quadratic tests of a translation kernel on the complex plane. -/

@[expose] public section
namespace UniqueCFT

open MeasureTheory

/-- Nonnegativity of every real quadratic form of the translation kernel. -/
def PlanePositive (D : ℂ → ℝ) : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ) (a : Fin n → ℝ),
    0 ≤ ∑ i, ∑ j, a i * a j * D (z i - z j)

/-- The constant mode of an integrable continuous positive plane kernel
is nonnegative. -/
theorem PlanePositive.integral_nonneg {D : ℂ → ℝ} (h : PlanePositive D)
    (hc : Continuous D) (hi : Integrable D volume) : 0 ≤ ∫ z, D z :=
  integral_nonneg_of_real_kernel h hc hi

end UniqueCFT
