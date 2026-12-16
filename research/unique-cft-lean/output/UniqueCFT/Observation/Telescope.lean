module

public import UniqueCFT.Observation.Priority
public import UniqueCFT.Observation.TelescopeIndex
public import Mathlib.Probability.Moments.Covariance

/-! Covariance of the log likelihood contrast after revealing the signal.
The sum is over the entire grid, including any cells frozen in the boundary
mask. Such cells have zero increments. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory ProbabilityTheory Finset

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

theorem averageIncrement_eq_smul_sum (L : Finset ι → Ω → ℝ) (z : ι) :
    averageIncrement L z = (Fintype.card (Priority ι) : ℝ)⁻¹ •
      ∑ π : Priority ι, cellIncrement L z (π.predecessors z) := by
  ext x
  rw [averageIncrement_apply, Fintype.expect_eq_sum_div_card, Pi.smul_apply,
    smul_eq_mul, Finset.sum_apply, div_eq_inv_mul]

variable [MeasurableSpace Ω] {μ : Measure Ω} {L : Finset ι → Ω → ℝ} {F : Ω → ℝ}

/-- Uniform averaging only uses the integrability of each deterministic mask. -/
theorem memLp_averageIncrement (hL : ∀ S, MemLp (L S) 2 μ) (z : ι) :
    MemLp (averageIncrement L z) 2 μ := by
  rw [averageIncrement_eq_smul_sum]
  apply MemLp.const_smul
  exact memLp_finsetSum' _ fun π _ => (hL _).sub (hL _)

variable [IsFiniteMeasure μ]

/-- The initial observation uses the boundary signal alone. The terminal
observation uses the full signal. Both are coupled to the same test. -/
theorem covariance_telescope (hL : ∀ S, MemLp (L S) 2 μ) (hF : MemLp F 2 μ) :
    ProbabilityTheory.covariance (L univ) F μ = ProbabilityTheory.covariance (L ∅) F μ +
      ∑ z, ProbabilityTheory.covariance (averageIncrement L z) F μ := by
  rw [← covariance_sum_left (memLp_averageIncrement hL) hF, sum_averageIncrement,
    covariance_sub_left (hL _) (hL _) hF, add_sub_cancel]

theorem covariance_telescope_div (hL : ∀ S, MemLp (L S) 2 μ) (hF : MemLp F 2 μ) (h : ℝ) :
    ProbabilityTheory.covariance (L univ) F μ / (2 * h) = ProbabilityTheory.covariance (L ∅) F μ / (2 * h) +
      ∑ z, ProbabilityTheory.covariance (averageIncrement L z) F μ / (2 * h) := by
  rw [covariance_telescope hL hF, add_div, sum_div]

/-- Identify a table by any equivalence between its indices and the
physical grid. The cell hypotheses involve only the raw increments. -/
theorem Table.telescope (T : Table) (e : T.Index ≃ ι) (h : ℝ)
    (hL : ∀ S, MemLp (L S) 2 μ) (hF : MemLp F 2 μ)
    (ht : T.covariance = ProbabilityTheory.covariance (L univ) F μ)
    (hb : T.boundary = ProbabilityTheory.covariance (L ∅) F μ / (2 * h))
    (hr : ∀ i, (T.cell i).raw = ProbabilityTheory.covariance (averageIncrement L (e i)) F μ / (2 * h)) :
    T.covariance / (2 * h) = T.boundary + (T.core.total + ∑ i, (T.outer i).total) := by
  rw [ht, hb, covariance_telescope_div hL hF, ← T.sum_raw]
  simp_rw [hr]
  rw [e.sum_comp (fun z => ProbabilityTheory.covariance (averageIncrement L z) F μ / (2 * h))]

/-- The telescoping field of a controlled table carries no replacement error. -/
theorem Table.telescope_le (T : Table) (e : T.Index ≃ ι) (s : Scale)
    (hL : ∀ S, MemLp (L S) 2 μ) (hF : MemLp F 2 μ)
    (ht : T.covariance = ProbabilityTheory.covariance (L univ) F μ)
    (hb : T.boundary = ProbabilityTheory.covariance (L ∅) F μ / (2 * s.h))
    (hr : ∀ i, (T.cell i).raw = ProbabilityTheory.covariance (averageIncrement L (e i)) F μ / (2 * s.h))
    {ε : ℝ} (hε : 0 ≤ ε) :
    |T.covariance / (2 * s.h) - (T.boundary + (T.core.total + ∑ i, (T.outer i).total))| ≤ ε := by
  rw [T.telescope e s.h hL hF ht hb hr, sub_self, abs_zero]
  exact hε

end UniqueCFT.Observation
end
