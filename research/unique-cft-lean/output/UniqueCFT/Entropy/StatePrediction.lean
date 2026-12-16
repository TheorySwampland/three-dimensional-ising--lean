module

public import UniqueCFT.Entropy.StateDeficit
import Mathlib.Tactic.Linarith

/-!
# Exterior prediction and purity of the diagonal

For a positive summand, the predicted diagonal converges along every
exhaustion outside a fixed finite buffer. Uniform relative mixing then
makes this diagonal a constant multiple of the original spin law.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open MeasureTheory Filter
open scoped Topology

variable {ι : Type*} [DecidableEq ι] {s t u : Finset ι} (ν : ProbabilityMeasure (ι → Bool))

/-- Distant pattern probabilities have an arbitrarily accurate multiplicative
upper bound, uniformly in the size and shape of the distant region. -/
def FarMixing : Prop :=
  ∀ (s : Finset ι) (D : ℝ), 1 < D → ∃ u : Finset ι, s ⊆ u ∧
    ∀ (t : Finset ι), Disjoint t u → ∀ (x : Pattern s) (z : Pattern t),
      jointWeight ν x z ≤ D * weight ν x * weight ν z

theorem prediction_marginal (F : PositiveNet ι) (hd : Disjoint s t) (hu : s ∪ t = u)
    (v : Finset ι) (x : Pattern s) :
    prediction ν F v x = ∑ y : Pattern t, prediction ν F v ((split hd hu).symm (x,y)) := by
  unfold prediction
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_mul]
  simp only [jointWeight, cylinder_split_symm, Set.inter_right_comm (cylinder x) _ (cylinder z)]
  rw [sum_inter_cylinder ν t ((measurableSet_cylinder x).inter (measurableSet_cylinder z))]

namespace Decomposition

variable {ν} {F G : PositiveNet ι} (h : Decomposition ν F G)
include h

theorem tendsto_prediction (x : Pattern s) :
    Tendsto (fun v : Finset ι => prediction ν F (v \ s) x) atTop (𝓝 (F.diag x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (g := fun v => ∑ y : Pattern s,
    Real.sqrt (8 * (reduction ν s (v \ s) x y - localState ν s x y)))
      (fun _ => norm_nonneg _) (fun v => ?_) ?_
  · rw [Real.norm_eq_abs, abs_sub_comm]
    exact h.prediction_error disjoint_sdiff_self_right x
  · have ht (y : Pattern s) :
        Tendsto (fun v : Finset ι => Real.sqrt (8 * (reduction ν s (v \ s) x y -
          localState ν s x y))) atTop (𝓝 0) := by
      simpa only [sub_self, mul_zero, Real.sqrt_zero] using
        (((tendsto_reduction_apply ν x y).sub_const (localState ν s x y)).const_mul 8).sqrt
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun y _ => ht y)

/-- An arbitrarily enlarged buffer still predicts the smaller diagonal. -/
theorem tendsto_prediction_of_subset (hs : s ⊆ u) (x : Pattern s) :
    Tendsto (fun v : Finset ι => prediction ν F (v \ u) x) atTop (𝓝 (F.diag x)) := by
  have hu := Finset.union_sdiff_of_subset hs
  have hd : Disjoint s (u \ s) := disjoint_sdiff_self_right
  rw [F.diag_marginal hd hu x]
  refine (tendsto_finsetSum Finset.univ fun y _ =>
    h.tendsto_prediction ((split hd hu).symm (x,y))).congr' ?_
  exact Eventually.of_forall fun v => (prediction_marginal ν F hd hu (v \ u) x).symm

private theorem diag_le_mul (hm : FarMixing ν) (x : Pattern s) :
    F.diag x ≤ F.mass * weight ν x := by
  have hlim : Tendsto (fun D : ℝ => D * weight ν x * F.mass) (𝓝[>] 1)
      (𝓝 (F.mass * weight ν x)) := by
    simpa only [id_eq, one_mul, mul_comm (weight ν x) F.mass] using
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Set.Ioi 1))).mul_const
        (weight ν x)).mul_const F.mass
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with D hD
  obtain ⟨u, hs, hm'⟩ := hm s D hD
  apply le_of_tendsto (h.tendsto_prediction_of_subset hs x)
  refine Eventually.of_forall fun v => ?_
  rw [← F.sum_diag (v \ u), Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  refine (mul_le_mul_of_nonneg_right (hm' (v \ u) disjoint_sdiff_self_left x z)
    (div_nonneg (F.diag_nonneg z) (weight_nonneg ν z))).trans_eq ?_
  rw [mul_assoc (D * _)]
  by_cases hz : weight ν z = 0
  · have hz' := le_antisymm ((h.diag_le z).trans_eq hz) (F.diag_nonneg z)
    rw [hz', zero_div, mul_zero]
  rw [mul_div_cancel₀ _ hz]

theorem diag_eq_mul (hm : FarMixing ν) (x : Pattern s) :
    F.diag x = F.mass * weight ν x := by
  refine le_antisymm (h.diag_le_mul hm x) ?_
  linarith only [h.swap.diag_le_mul hm x, h.diag_add x,
    congrArg (fun c => c * weight ν x) h.mass_add]

end Decomposition
end UniqueCFT.Entropy
end
