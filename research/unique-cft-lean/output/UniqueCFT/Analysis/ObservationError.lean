module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The four errors in the centered variation of a Gaussian observation.
The scales are real so that this bound can be used before choosing a grid. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

/-- The finite difference, exterior, screening, and summed cell terms. -/
def observationError (q η δ : ℝ) (j : ℕ) (N M L h : ℝ) : ℝ :=
  (N^8 * L^2 + M^5 * N^2 * L^2) * N^δ * h^(1 - 2*δ) +
  N^4 * L^(1 - q) * h^(-δ) +
  N^3 * (1 + Real.log L) * M^(-(j : ℝ)) / h +
  (1 + Real.log N) * M^9 * N^(-η + δ) * h^(-δ)

theorem observationError_nonneg {q η δ : ℝ} {j : ℕ} {N M L h : ℝ}
    (hN : 1 ≤ N) (hM : 0 ≤ M) (hL : 1 ≤ L) (hh : 0 ≤ h) :
    0 ≤ observationError q η δ j N M L h := by
  have hlogN := Real.log_nonneg hN
  have hlogL := Real.log_nonneg hL
  have hN' := zero_le_one.trans hN
  have hL' := zero_le_one.trans hL
  unfold observationError
  positivity

end UniqueCFT
end
