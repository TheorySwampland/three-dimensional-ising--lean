module

public import UniqueCFT.Observation.Collision.Branch
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the collision decomposition in L²

Four slots suffice for the removed labels and their nearby witnesses.
Repeated entries fill unused slots. The polynomial number of choices and
all dyadic losses are absorbed into a single constant per label.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision

open MeasureTheory

/-- Four ordered labels together with a branch and its dyadic levels. -/
abbrev Index (n N : ℕ) := (Fin 4 → Fin n) × Branch N

theorem lpNorm_two_eq_sqrt {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {F : Z → ℝ}
    (h : AEStronglyMeasurable F μ) :
    lpNorm F 2 μ = Real.sqrt (∫ z, F z ^ 2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) h]
  simp [Real.sqrt_eq_rpow]

theorem lpNorm_two_prod {B X : Type*} [MeasurableSpace B] [MeasurableSpace X]
    {ρ : Measure B} {μ : Measure X} [SigmaFinite ρ] [SigmaFinite μ]
    {F : B × X → ℝ} (h : MemLp F 2 (ρ.prod μ)) :
    lpNorm F 2 (ρ.prod μ) = Real.sqrt (∫ b, ∫ x, F (b, x) ^ 2 ∂μ ∂ρ) := by
  rw [lpNorm_two_eq_sqrt h.aestronglyMeasurable, integral_prod _ h.integrable_sq]

namespace Regime

variable (s : Regime) {n N : ℕ}

/-- Exponential factor after summing all label choices and dyadic scales. -/
def constant (C : ℝ) : ℝ := 16 * s.totalWeight * C

theorem label_count (n : ℕ) :
    (n : ℝ) ^ 4 * s.totalWeight ≤ (16 * s.totalWeight) ^ n := by
  by_cases hn : n = 0
  · simp [hn]
  have h₁ : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self.le
  have h₂ : (n : ℝ) ^ 4 ≤ (16 : ℝ) ^ n := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 4).trans_eq ?_
    rw [pow_right_comm]
    norm_num
  rw [mul_pow]
  exact mul_le_mul h₂ (le_self_pow₀ s.one_le_totalWeight hn)
    (zero_le_one.trans s.one_le_totalWeight) (by positivity)

theorem sum_index_le (n N : ℕ) : (∑ i : Index n N, s.cost n i.2) ≤
    (16 * s.totalWeight) ^ n * s.target n := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_left (s.sum_cost_le n N) (by positivity)).trans ?_
  rw [mul_comm (s.target n), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (s.label_count n) (s.target_pos n).le

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {H C : ℝ}

/-- The derivative estimate for any finite decomposition obeying the
seven local estimates. Constants do not depend on the cutoff `N`. -/
theorem derivative_bound (hH : 0 ≤ H) (hC : 0 ≤ C) {F : Z → ℝ}
    {G : Index n N → Z → ℝ} (he : F = ∑ i, G i)
    (hi : ∀ i, MemLp (G i) 2 μ)
    (hg : ∀ i, lpNorm (G i) 2 μ ≤
      H * C ^ n * Real.sqrt (n.factorial : ℝ) * s.cost n i.2) :
    MemLp F 2 μ ∧ lpNorm F 2 μ ≤
      H * s.constant C ^ n * Real.sqrt (n.factorial : ℝ) * s.target n := by
  rw [he]
  refine ⟨memLp_finsetSum' _ (fun i _ => hi i), ?_⟩
  refine (lpNorm_sum_le (fun i _ => hi i) (by norm_num)).trans ?_
  refine (Finset.sum_le_sum fun i _ => hg i).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (s.sum_index_le n N) (by positivity)).trans_eq ?_
  rw [constant, mul_pow (16 * s.totalWeight)]
  ring

end Regime
end UniqueCFT.Observation.Collision
end
