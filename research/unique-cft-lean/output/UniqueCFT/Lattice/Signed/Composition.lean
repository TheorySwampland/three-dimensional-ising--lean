module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The second exterior minor of a product factors into a double
average of exterior minors. The weights may be arbitrarily small.
We keep the factor one half from symmetrization. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

variable {I : Type*} [Fintype I] {p : I → ℝ} {K L : ℝ}

private theorem pair_minor (p : I → ℝ) (A B C D : I → ℝ) :
    2 * ((∑ i, A i * C i / p i) * (∑ j, B j * D j / p j) -
      (∑ i, A i * D i / p i) * (∑ j, B j * C j / p j)) =
    ∑ i, ∑ j, (A i * B j - A j * B i) * (C i * D j - C j * D i) / (p i * p j) := by
  let E i j := A i * C i / p i * (B j * D j / p j) -
    A i * D i / p i * (B j * C j / p j)
  have he : ((∑ i, A i * C i / p i) * (∑ j, B j * D j / p j) -
      (∑ i, A i * D i / p i) * (∑ j, B j * C j / p j)) = ∑ i, ∑ j, E i j := by
    simp only [E, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
  rw [he, two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [E, div_mul_div_comm, mul_comm (p j) (p i)]
  ring

/-- Composition of two normalized determinant estimates across a
separating finite probability record. -/
theorem minor_composition (hp : ∀ i, 0 < p i) (ht : ∑ i, p i = 1)
    (hK : 0 ≤ K) (A B C D : I → ℝ)
    (h₁ : ∀ i j, |A i * B j - A j * B i| ≤ K * p i * p j)
    (h₂ : ∀ i j, |C i * D j - C j * D i| ≤ L * p i * p j) :
    |(∑ i, A i * C i / p i) * (∑ j, B j * D j / p j) -
      (∑ i, A i * D i / p i) * (∑ j, B j * C j / p j)| ≤ K * L / 2 := by
  rw [le_div_iff₀ (zero_lt_two : (0 : ℝ) < 2), mul_comm _ (2 : ℝ), ← abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
    ← abs_mul, pair_minor]
  have hsum : (∑ i, ∑ j, K * L * p i * p j) = K * L := by
    simp only [← Finset.mul_sum, ht, mul_one]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hsum.le)
  refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  have hij := mul_pos (hp i) (hp j)
  rw [abs_div, abs_of_pos hij, abs_mul, div_le_iff₀ hij]
  exact (mul_le_mul (h₁ i j) (h₂ i j) (abs_nonneg _)
    (mul_nonneg (mul_nonneg hK (hp i).le) (hp j).le)).trans_eq (by ring)

end UniqueCFT.Mixing
end
