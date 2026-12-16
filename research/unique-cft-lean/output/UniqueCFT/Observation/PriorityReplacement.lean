module

public import UniqueCFT.Observation.PriorityBound
public import UniqueCFT.Observation.CellCovariance
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Single-cell replacement before division by the finite-difference step.
The bound applies to increments at each deterministic predecessor mask,
so it does not require independence between the noises used by two masks. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    {E h B d : ℝ}

/-- Absolute moment control for a uniform finite mixture. -/
theorem integral_abs_finite_average_le [Nonempty ι] {X : ι → Ω → ℝ}
    (hX : ∀ i, Integrable (X i) μ) (hb : ∀ i, (∫ x, |X i x| ∂μ) ≤ E) :
    (∫ x, |𝔼 i, X i x| ∂μ) ≤ E := by
  have hi : Integrable (fun x => 𝔼 i, X i x) μ := by
    simp_rw [Fintype.expect_eq_sum_div_card]
    exact (integrable_finsetSum _ fun i _ => hX i).div_const _
  have hs : Integrable (fun x => 𝔼 i, |X i x|) μ := by
    simp_rw [Fintype.expect_eq_sum_div_card]
    exact (integrable_finsetSum _ fun i _ => (hX i).abs).div_const _
  refine (integral_mono hi.abs hs (fun x => abs_expect_le _ _)).trans ?_
  rw [integral_finite_average (X := fun i x => |X i x|) (fun i => (hX i).abs)]
  exact expect_le univ_nonempty (fun i _ => hb i)

variable [DecidableEq ι] [IsProbabilityMeasure μ]
    {L G H : Finset ι → Ω → ℝ} {F : Ω → ℝ}

/-- The L¹ cost of replacing a single-cell increment after priority averaging. -/
theorem integral_abs_averageIncrement_sub_le (hL : ∀ S, MemLp (L S) 2 μ)
    (hG : ∀ S, MemLp (G S) 2 μ) (z : ι)
    (h : ∀ S, z ∉ S → (∫ x, |cellIncrement L z S x - cellIncrement G z S x| ∂μ) ≤ E) :
    (∫ x, |averageIncrement L z x - averageIncrement G z x| ∂μ) ≤ E := by
  let : Nonempty (Priority ι) := ⟨Fintype.equivFin ι⟩
  simp_rw [averageIncrement_apply, ← Finset.expect_sub_distrib]
  refine integral_abs_finite_average_le
    (X := fun π : Priority ι => cellIncrement L z (π.predecessors z) -
      cellIncrement G z (π.predecessors z)) ?_ (fun π => h _ (π.notMem_predecessors z))
  intro π
  exact (((hL _).sub (hL _)).sub ((hG _).sub (hG _))).integrable (by norm_num)

/-- Centering a bounded test and division by twice h give a total loss
of precisely 1/h. -/
theorem covariance_averageIncrement_sub_div_le (hL : ∀ S, MemLp (L S) 2 μ)
    (hG : ∀ S, MemLp (G S) 2 μ) (hF : MemLp F 2 μ) (hf : ∀ᵐ x ∂μ, |F x| ≤ 1)
    (z : ι) (hh : 0 < h)
    (he : ∀ S, z ∉ S → (∫ x, |cellIncrement L z S x - cellIncrement G z S x| ∂μ) ≤ E) :
    |covariance (averageIncrement L z) F μ / (2 * h) -
      covariance (averageIncrement G z) F μ / (2 * h)| ≤ E / h := by
  have hl := memLp_averageIncrement hL z
  have hg := memLp_averageIncrement hG z
  rw [← sub_div, ← covariance_sub_left hl hg hF, abs_div, abs_of_pos (by positivity : 0 < 2 * h)]
  refine (div_le_div_of_nonneg_right ((abs_covariance_le_two (hl.sub hg) hF hf).trans
    (mul_le_mul_of_nonneg_left (integral_abs_averageIncrement_sub_le hL hG z he)
      (by norm_num : (0 : ℝ) ≤ 2))) (by positivity : 0 ≤ 2 * h)).trans_eq ?_
  exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)

/-- The three signed observables use the same mask and order at the
global, local and corrected stages. -/
def Scale.priorityCell (s : Scale) (μ : Measure Ω) (F : Ω → ℝ)
    (L G H : Finset ι → Ω → ℝ) (z : ι) : Cell where
  raw := covariance (averageIncrement L z) F μ / (2 * s.h)
  localized := covariance (averageIncrement G z) F μ / (2 * s.h)
  corrected := covariance (averageIncrement H z) F μ / (2 * s.h)

/-- Screening and deformation bounds are applied to the original
increments and only then divided by twice the deformation parameter. -/
theorem Scale.controlled_priorityCell (s : Scale) (hL : ∀ S, MemLp (L S) 2 μ)
    (hG : ∀ S, MemLp (G S) 2 μ) (hH : ∀ S, MemLp (H S) 2 μ)
    (hF : MemLp F 2 μ) (hf : ∀ᵐ x ∂μ, |F x| ≤ 1) (z : ι)
    (hs : ∀ S, z ∉ S → (∫ x, |cellIncrement L z S x - cellIncrement G z S x| ∂μ) ≤
      B * s.M ^ (-(s.j : ℝ)))
    (hc : ∀ S, z ∉ S → (∫ x, |cellIncrement G z S x - cellIncrement H z S x| ∂μ) ≤
      B * (s.M ^ 5 * (d / s.N * s.L * s.h ^ 2) ^ (1 - s.δ))) :
    s.ControlledReplacement B d (s.priorityCell μ F L G H z) := by
  constructor
  · exact (covariance_averageIncrement_sub_div_le hL hG hF hf z s.hh hs).trans_eq
      (mul_div_assoc _ _ _)
  · exact (covariance_averageIncrement_sub_div_le hG hH hF hf z s.hh hc).trans_eq
      (mul_div_assoc _ _ _)

end UniqueCFT.Observation
end
