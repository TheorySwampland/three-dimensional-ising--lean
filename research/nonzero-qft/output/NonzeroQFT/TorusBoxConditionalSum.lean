module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Disintegration of finite Gibbs expectations into finite conditional expectations. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

variable {Ω O I : Type*} [Fintype Ω] [Fintype O] [Fintype I]

/-- Partition the expectation numerator into its conditional means, with each
outside configuration weighted by its full conditional partition function. -/
theorem weighted_sum_eq_conditional_means (e : Ω ≃ O × I) (W : Ω → ℝ)
    (Z : O → ℝ) (w : O → I → ℝ) (f : Ω → ℝ) (hw : ∀ o, 0 < ∑ i, w o i)
    (hfactor : ∀ o i, W (e.symm (o,i)) = Z o * w o i) :
    (∑ x, f x * W x) = ∑ o, (Z o * ∑ i, w o i) *
      ((∑ i, f (e.symm (o,i)) * w o i) / (∑ i, w o i)) := by
  rw [← e.symm.sum_comp (fun x => f x * W x), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp only [hfactor]
  rw [mul_assoc, mul_div_cancel₀ _ (hw o).ne', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- An upper bound for each finite conditional mean bounds the full Gibbs mean. -/
theorem weighted_average_le_of_conditionals (e : Ω ≃ O × I) (W : Ω → ℝ)
    (Z : O → ℝ) (w : O → I → ℝ) (f : Ω → ℝ) (M : ℝ)
    (hW : 0 < ∑ x, W x) (hZ : ∀ o, 0 ≤ Z o) (hw : ∀ o, 0 < ∑ i, w o i)
    (hfactor : ∀ o i, W (e.symm (o,i)) = Z o * w o i)
    (hinner : ∀ o, (∑ i, f (e.symm (o,i)) * w o i) / (∑ i, w o i) ≤ M) :
    (∑ x, f x * W x) / (∑ x, W x) ≤ M := by
  apply (div_le_iff₀ hW).mpr
  rw [weighted_sum_eq_conditional_means e W Z w f hw hfactor]
  have hsum : ∑ x, W x = ∑ o, Z o * ∑ i, w o i := by
    rw [← e.symm.sum_comp W, Fintype.sum_prod_type]
    simp only [hfactor, Finset.mul_sum]
  rw [hsum,mul_comm M,Finset.sum_mul]
  exact Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (hinner o) (mul_nonneg (hZ o) (hw o).le)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
