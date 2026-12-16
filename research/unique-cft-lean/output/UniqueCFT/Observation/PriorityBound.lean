module

public import UniqueCFT.Observation.Telescope
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

/-! The L² bound for a corrected local increment survives averaging over
orders without any independence assumptions on the masked inputs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory Finset
open scoped BigOperators

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ}

/-- Uniform finite averaging and expectation commute for integrable arrays. -/
theorem integral_finite_average {X : ι → Ω → ℝ} (hX : ∀ i, Integrable (X i) μ) :
    (∫ x, 𝔼 i, X i x ∂μ) = 𝔼 i, ∫ x, X i x ∂μ := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum _ (fun i _ => hX i)]

/-- Jensen's inequality for a finite family of square-integrable observables. -/
theorem integral_sq_finite_average_le [Nonempty ι] {X : ι → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 μ) (hb : ∀ i, (∫ x, X i x ^ 2 ∂μ) ≤ B ^ 2) :
    (∫ x, (𝔼 i, X i x) ^ 2 ∂μ) ≤ B ^ 2 := by
  have hi : MemLp (fun x => 𝔼 i, X i x) 2 μ := by
    simp_rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
    exact (memLp_finsetSum _ fun i _ => hX i).const_mul _
  have hs : Integrable (fun x => 𝔼 i, X i x ^ 2) μ := by
    simp_rw [Fintype.expect_eq_sum_div_card]
    exact (integrable_finsetSum _ fun i _ => (hX i).integrable_sq).div_const _
  refine (integral_mono hi.integrable_sq hs ?_).trans ?_
  · intro x
    simpa only [mul_one, one_pow, Fintype.expect_const] using
      (expect_mul_sq_le_sq_mul_sq univ (fun i => X i x) (fun _ => 1))
  · rw [integral_finite_average (X := fun i x => X i x ^ 2) (fun i => (hX i).integrable_sq)]
    exact Finset.expect_le univ_nonempty (fun i _ => hb i)

/-- The factor two comes from taking the difference of the two masks. -/
theorem integral_sq_sub_le {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hx : (∫ x, X x ^ 2 ∂μ) ≤ B ^ 2) (hy : (∫ x, Y x ^ 2 ∂μ) ≤ B ^ 2) :
    (∫ x, (X x - Y x) ^ 2 ∂μ) ≤ (2 * B) ^ 2 := by
  have hi := hX.integrable_sq.add hY.integrable_sq
  refine (integral_mono (hX.sub hY).integrable_sq (hi.const_mul 2) ?_).trans ?_
  · intro x
    simp only [Pi.sub_apply, Pi.add_apply]
    nlinarith [sq_nonneg (X x + Y x)]
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add hX.integrable_sq hY.integrable_sq]
    linarith

variable [DecidableEq ι] {L : Finset ι → Ω → ℝ}

/-- A uniform bound on single-cell increments transfers directly to the
order-averaged random variable. -/
theorem integral_sq_averageIncrement_le (hL : ∀ S, MemLp (L S) 2 μ) (z : ι)
    (h : ∀ S, z ∉ S → (∫ x, cellIncrement L z S x ^ 2 ∂μ) ≤ B ^ 2) :
    (∫ x, averageIncrement L z x ^ 2 ∂μ) ≤ B ^ 2 := by
  let : Nonempty (Priority ι) := ⟨Fintype.equivFin ι⟩
  simp_rw [averageIncrement_apply]
  exact integral_sq_finite_average_le (X := fun π : Priority ι => cellIncrement L z (π.predecessors z))
    (fun _ => (hL _).sub (hL _)) (fun π => h _ (π.notMem_predecessors z))

/-- The two signs of the deformation are already paired in L. A uniform
deformation bound for every deterministic mask gives the corrected
increment bound without summing over the number of masks. -/
theorem integral_sq_averageIncrement_of_masks_le (hL : ∀ S, MemLp (L S) 2 μ) (z : ι)
    (h : ∀ S, (∫ x, L S x ^ 2 ∂μ) ≤ B ^ 2) :
    (∫ x, averageIncrement L z x ^ 2 ∂μ) ≤ (2 * B) ^ 2 := by
  apply integral_sq_averageIncrement_le hL z
  intro S _
  exact integral_sq_sub_le (hL _) (hL _) (h _) (h _)

end UniqueCFT.Observation
end
