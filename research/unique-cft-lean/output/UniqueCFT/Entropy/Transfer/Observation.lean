module

public import UniqueCFT.Entropy.Transfer.Product

/-! Finite tests under the original joint sampling law. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.Entropy.Transfer

open MeasureTheory
open scoped Classical

variable {ι P Q : Type*} [DecidableEq ι]
    (ν : ProbabilityMeasure (ι → Bool)) (s t : Finset ι)

lemma measurable_test (F : Pattern s → Pattern t → ℝ) :
    Measurable (fun ω => F (readPattern s ω) (readPattern t ω)) := by
  rw [atom_sum (readPattern s) (readPattern t) F]
  refine Finset.measurable_fun_sum _ fun b _ => Finset.measurable_fun_sum _ fun a _ =>
    measurable_const.indicator ?_
  exact (measurableSet_cylinder a).inter (measurableSet_cylinder b)

lemma integral_test (F : Pattern s → Pattern t → ℝ) :
    (∫ ω, F (readPattern s ω) (readPattern t ω) ∂ν.toMeasure) =
      ∑ a, ∑ b, pair ν s t a b * F a b := by
  rw [atom_sum (readPattern s) (readPattern t) F, Finset.sum_comm]
  have hm (a : Pattern s) (b : Pattern t) :
      MeasurableSet {ω | readPattern s ω = a ∧ readPattern t ω = b} :=
    (measurableSet_cylinder a).inter (measurableSet_cylinder b)
  have hi (a : Pattern s) (b : Pattern t) : Integrable
      ({ω | readPattern s ω = a ∧ readPattern t ω = b}.indicator (fun _ => F a b)) ν.toMeasure :=
    (integrable_const _).indicator (hm a b)
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun a _ => hi a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ fun a _ => hi a b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_indicator_const _ (hm a b), smul_eq_mul]
  rfl

lemma integral_cell (π : Pattern s → P) (σ : Pattern t → Q) (i : P) (j : Q) :
    (∫ ω, if π (readPattern s ω) = i ∧ σ (readPattern t ω) = j then 1 else 0 ∂ν.toMeasure) =
      coarse (pair ν s t) π σ i j := by
  rw [integral_test ν s t (fun a b => if π a = i ∧ σ b = j then 1 else 0)]
  unfold coarse cell
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : π a = i <;> simp [ha, mul_ite]

end UniqueCFT.Entropy.Transfer
end
