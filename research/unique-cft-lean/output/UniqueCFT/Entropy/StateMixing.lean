module

public import UniqueCFT.Entropy.StateLimit
public import UniqueCFT.Analysis.Odds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A reverse bound on square-root overlap

Cauchy-Schwarz controls overlaps from above. A cross-ratio estimate on
the conditional two-block table controls the loss in the other direction.
This uses no division by probabilities and applies even to zero rows.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open MeasureTheory Mixing

variable {α β : Type*} [Fintype β]

/-- A cross-ratio bound D⁴ costs at most a factor D in the Hellinger
affinity of any two rows. -/
theorem overlap_of_crossRatio {P : α → β → ℝ} {D : ℝ}
    (hp : ∀ x w, 0 ≤ P x w) (hD : 0 ≤ D) (h : CrossRatioBound P (D ^ 4))
    (x y : α) :
    Real.sqrt (∑ w, P x w) * Real.sqrt (∑ w, P y w) ≤
      D * ∑ w, Real.sqrt (P x w) * Real.sqrt (P y w) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun w _ => hp x w),
    Real.sq_sqrt (Finset.sum_nonneg fun w _ => hp y w), mul_pow, sq (∑ _, _),
    Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun v _ => ?_
  apply le_of_sq_le_sq _ (by positivity)
  have he := mul_le_mul_of_nonneg_right (h x y w v) (mul_nonneg (hp x w) (hp y v))
  rw [sq (P x w * P y v)]
  refine he.trans (le_of_eq ?_)
  simp only [mul_pow, Real.sq_sqrt (hp _ _)]
  ring

variable {ι : Type*} [DecidableEq ι] (ν : ProbabilityMeasure (ι → Bool))

/-- The near pattern is fixed, while the rows and columns record the
observed region and the remote exterior. -/
def pinnedTable (s t : Finset ι) {u : Finset ι} (z : Pattern u)
    (x : Pattern s) (w : Pattern t) : ℝ :=
  ν.toMeasure.real ((cylinder x ∩ cylinder z) ∩ cylinder w)

theorem reduction_le_of_pinnedTable {s t u v : Finset ι}
    (hd : Disjoint t u) (hv : t ∪ u = v) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ z : Pattern t, CrossRatioBound (pinnedTable ν s u z) (D ^ 4))
    (x y : Pattern s) :
    reduction ν s t x y ≤ D * reduction ν s v x y := by
  rw [reduction_split ν hd hv, Finset.mul_sum, reduction_apply]
  refine Finset.sum_le_sum fun z _ => ?_
  have he := overlap_of_crossRatio (fun _ _ => measureReal_nonneg) hD (h z) x y
  rw [sum_inter_cylinder ν u ((measurableSet_cylinder x).inter (measurableSet_cylinder z)),
    sum_inter_cylinder ν u ((measurableSet_cylinder y).inter (measurableSet_cylinder z))] at he
  exact he

end UniqueCFT.Entropy
end
