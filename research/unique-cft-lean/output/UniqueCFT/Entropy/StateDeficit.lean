module

public import UniqueCFT.Entropy.StateNet
import Mathlib.Tactic.Ring

/-!
# Recovering a diagonal summand from an exterior record

Saturation of the overlap controls the variation, among interior
outcomes, of the fraction of total mass assigned to a positive summand.
Summing the squared error over exterior records only costs the original
overlap deficit. Null records need no regularization.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open MeasureTheory

variable {ι : Type*} {s t u : Finset ι} (ν : ProbabilityMeasure (ι → Bool))

def jointWeight (x : Pattern s) (z : Pattern t) : ℝ :=
  ν.toMeasure.real (cylinder x ∩ cylinder z)

theorem jointWeight_nonneg (x : Pattern s) (z : Pattern t) : 0 ≤ jointWeight ν x z :=
  measureReal_nonneg

theorem jointWeight_le (x : Pattern s) (z : Pattern t) : jointWeight ν x z ≤ weight ν z :=
  measureReal_mono Set.inter_subset_right

variable [DecidableEq ι]

theorem sum_jointWeight (x : Pattern s) (t : Finset ι) :
    ∑ z : Pattern t, jointWeight ν x z = weight ν x :=
  sum_inter_cylinder ν t (measurableSet_cylinder x)

theorem sum_jointWeight_left (s : Finset ι) (z : Pattern t) :
    ∑ x : Pattern s, jointWeight ν x z = weight ν z := by
  simp only [jointWeight, Set.inter_comm _ (cylinder z)]
  exact sum_inter_cylinder ν s (measurableSet_cylinder z)


theorem weight_join (hd : Disjoint s t) (hu : s ∪ t = u) (x : Pattern s) (z : Pattern t) :
    weight ν ((split hd hu).symm (x,z)) = jointWeight ν x z := by
  rw [weight, cylinder_split_symm, jointWeight]

/-- Prediction from the exterior using the exterior mass fraction of a summand. -/
def prediction (F : PositiveNet ι) (t : Finset ι) (x : Pattern s) : ℝ :=
  ∑ z : Pattern t, jointWeight ν x z * (F.diag z / weight ν z)

namespace Decomposition

variable {ν} {F G : PositiveNet ι} (h : Decomposition ν F G)

private def deficit (ν : ProbabilityMeasure (ι → Bool)) (hd : Disjoint s t)
    (x y : Pattern s) (z : Pattern t) : ℝ :=
  Real.sqrt (jointWeight ν x z) * Real.sqrt (jointWeight ν y z) -
    localState ν (s ∪ t) ((split hd rfl).symm (x,z)) ((split hd rfl).symm (y,z))

private theorem deficit_nonneg (hd : Disjoint s t) (x y : Pattern s) (z : Pattern t) :
    0 ≤ deficit ν hd x y z := by
  have he := (Complex.re_le_norm _).trans ((squareRootNet ν).norm_le
    ((split hd rfl).symm (x,z)) ((split hd rfl).symm (y,z)))
  rw [squareRootNet_diag, squareRootNet_diag, weight_join, weight_join] at he
  exact sub_nonneg.mpr he

private theorem sum_deficit (hd : Disjoint s t) (x y : Pattern s) :
    ∑ z : Pattern t, deficit ν hd x y z = reduction ν s t x y - localState ν s x y := by
  simp only [deficit, Finset.sum_sub_distrib, reduction_apply, jointWeight]
  rw [localState_marginal ν hd rfl x y]

include h

private theorem pair_error (hd : Disjoint s t) (x y : Pattern s) (z : Pattern t) :
    |(F.diag ((split hd rfl).symm (x,z)) * jointWeight ν y z -
      jointWeight ν x z * F.diag ((split hd rfl).symm (y,z))) / weight ν z| ≤
      Real.sqrt (weight ν z) * Real.sqrt (8 * deficit ν hd x y z) := by
  have h₁ (a : Pattern s) : F.diag ((split hd rfl).symm (a,z)) ≤ jointWeight ν a z :=
    (h.diag_le _).trans_eq (weight_join ν hd rfl a z)
  have h₀ (a : Pattern s) (ha : jointWeight ν a z = 0) :
      F.diag ((split hd rfl).symm (a,z)) = 0 :=
    le_antisymm ((h₁ a).trans_eq ha) (F.diag_nonneg _)
  have hge := mul_nonneg (Real.sqrt_nonneg (weight ν z))
    (Real.sqrt_nonneg (8 * deficit ν hd x y z))
  rcases (jointWeight_nonneg ν x z).eq_or_lt with hx|hx
  · simpa only [h₀ x hx.symm, hx.symm, zero_mul, sub_zero, zero_div, abs_zero] using hge
  rcases (jointWeight_nonneg ν y z).eq_or_lt with hy|hy
  · simpa only [h₀ y hy.symm, hy.symm, mul_zero, sub_zero, zero_div, abs_zero] using hge
  refine overlap_deficit_bound hx hy (jointWeight_le ν x z) (jointWeight_le ν y z)
    (F.diag_nonneg _) (h₁ x) (F.diag_nonneg _) (h₁ y) ?_
  simpa only [weight_join] using h.entry_le
    ((split hd rfl).symm (x,z)) ((split hd rfl).symm (y,z))

private theorem single_error (hd : Disjoint s t) (x : Pattern s) (z : Pattern t) :
    |F.diag ((split hd rfl).symm (x,z)) - jointWeight ν x z * (F.diag z / weight ν z)| ≤
      ∑ y : Pattern s, Real.sqrt (weight ν z) * Real.sqrt (8 * deficit ν hd x y z) := by
  have he : F.diag ((split hd rfl).symm (x,z)) - jointWeight ν x z * (F.diag z / weight ν z) =
      ∑ y : Pattern s, (F.diag ((split hd rfl).symm (x,z)) * jointWeight ν y z -
        jointWeight ν x z * F.diag ((split hd rfl).symm (y,z))) / weight ν z := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_jointWeight_left, ← F.diag_marginal_left hd rfl, sub_div, mul_div_assoc (jointWeight _ _ _)]
    by_cases hz : weight ν z = 0
    · have hz' := le_antisymm (((h.diag_le _).trans_eq (weight_join ν hd rfl x z)).trans
        ((jointWeight_le ν x z).trans_eq hz)) (F.diag_nonneg _)
      rw [hz', zero_mul, zero_div]
    rw [mul_div_cancel_right₀ _ hz]
  rw [he]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ =>
    h.pair_error hd x y z)

/-- The error is bounded by finitely many canonical overlap deficits. -/
theorem prediction_error (hd : Disjoint s t) (x : Pattern s) :
    |F.diag x - prediction ν F t x| ≤
      ∑ y : Pattern s, Real.sqrt (8 * (reduction ν s t x y - localState ν s x y)) := by
  rw [F.diag_marginal hd rfl x, prediction, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun z _ =>
    h.single_error hd x z).trans ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  have hc := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Pattern t))
    (fun z => weight_nonneg ν z) (fun z =>
      mul_nonneg (show (0 : ℝ) ≤ 8 by norm_num) (deficit_nonneg (ν := ν) hd x y z))
  rw [sum_weight, Real.sqrt_one, one_mul, ← Finset.mul_sum, sum_deficit] at hc
  exact hc

end Decomposition
end UniqueCFT.Entropy
end
