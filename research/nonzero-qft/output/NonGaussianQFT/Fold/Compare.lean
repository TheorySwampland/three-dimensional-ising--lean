module

public import NonGaussianQFT.Fold.Disclosure
public import NonGaussianQFT.Fold.Move
public import Mathlib.Analysis.Real.Sqrt

/-! Comparison of marked disclosures. A pointwise arithmetic–geometric
mean bound on the three exterior factors controls all marks at once. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

open Classical
open scoped BigOperators

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

namespace FoldedGraph

variable (M : FoldedGraph V E)

variable {W U : Finset V} {x y : V}

/-- The probability that at least one mark is attached is at most
the sum of the single-site pin probabilities. -/
theorem attach_avoid_lower (hw : W ⊆ M.side) :
    1 - ∑ w ∈ W, M.pairValue w (M.flip w) ≤
      M.attach (fun A => if Disjoint A W then 1 else 0) := by
  have h := M.attach_mono (F := fun _ => 1)
    (G := fun A => (if Disjoint A W then 1 else 0) +
      ∑ w ∈ W, if w ∈ A then (1 : ℝ) else 0) (fun A => by
        by_cases h : Disjoint A W
        · rw [ite_eq_left h]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by split <;> norm_num)
        rw [ite_eq_right h, zero_add]
        obtain ⟨w, ha, hw'⟩ := Finset.not_disjoint_iff.mp h
        exact le_trans (le_of_eq (ite_eq_left (α := ℝ) (t := 1) (e := 0) ha).symm)
          (Finset.single_le_sum (f := fun z => if z ∈ A then (1 : ℝ) else 0)
            (fun _ _ => by split <;> norm_num) hw'))
  rw [M.attach_one, M.attach_add, M.attach_sum W (fun w A => if w ∈ A then 1 else 0),
    Finset.sum_congr rfl (fun _ h => M.attach_pin (hw h))] at h
  exact sub_le_iff_le_add.mpr h

private theorem vacancy_add (hu : U ⊆ M.side) (W : Finset V) :
    2 * (M.full.markBlock U W * M.exterior U) ≤
      M.full.vacancy M.side W U + M.full.vacancy Finset.univ W U := by
  have he := M.exterior_upper hu
  have h := sq_nonneg (M.full.Z (M.side \ U) 0 / M.full.Z M.side 0 -
    M.full.Z (Finset.univ \ U) 0 / M.vacuum)
  unfold Graph.vacancy
  rw [← mul_add, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (M.full.markBlock_nonneg U W)
  unfold vacuum at h he
  linarith only [he, h]

theorem escape_le (hw : W ⊆ M.side) :
    M.escape W ≤ 2 * ∑ w ∈ W, M.pairValue w (M.flip w) := by
  have h := M.attach_avoid_lower hw
  rw [M.attach_avoid hw] at h
  have he := Finset.sum_le_sum (s := M.side.powerset.filter (fun U => W ⊆ U))
    fun U hU => M.vacancy_add (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1) W
  rw [← Finset.mul_sum, Finset.sum_add_distrib, M.full.sum_vacancy hw] at he
  unfold escape
  linarith only [h, he]

theorem escape_nonneg (W : Finset V) : 0 ≤ M.escape W := by
  unfold escape
  apply sub_nonneg.mpr
  rw [← M.full.sum_vacancy (Finset.subset_univ W)]
  apply Finset.sum_le_sum_of_subset_of_nonneg _
    (fun _ _ _ => M.full.vacancy_nonneg _ _ _)
  exact Finset.filter_subset_filter _ (Finset.powerset_mono.mpr (Finset.subset_univ _))

private theorem survival_restricted_gap (W : Finset V) (x y : V) :
    0 ≤ M.full.survival Finset.univ W x (M.flip y) - M.restricted W x y ∧
    M.full.survival Finset.univ W x (M.flip y) - M.restricted W x y ≤
      M.pairValue x (M.flip y) * M.escape W := by
  let full := (Finset.univ : Finset V).powerset.filter (fun U => W ⊆ U)
  let good := M.side.powerset.filter (fun U => W ⊆ U)
  have hsub : good ⊆ full := Finset.filter_subset_filter _
    (Finset.powerset_mono.mpr (Finset.subset_univ _))
  have hnorm : (∑ U ∈ full, M.full.vacancy Finset.univ W U) = 1 :=
    M.full.sum_vacancy (Finset.subset_univ W)
  unfold Graph.survival restricted escape
  rw [← hnorm, ← Finset.sum_sdiff_eq_sub hsub, ← Finset.sum_sdiff_eq_sub hsub, Finset.mul_sum]
  constructor
  · exact Finset.sum_nonneg fun _ _ =>
      mul_nonneg (M.full.vacancy_nonneg _ _ _) (M.full.corrIn_nonneg _ _ _)
  · refine Finset.sum_le_sum fun U _ => ?_
    rw [mul_comm (M.pairValue _ _)]
    exact mul_le_mul_of_nonneg_left (M.full.corrIn_le_corr Finset.sdiff_subset _ _)
      (M.full.vacancy_nonneg _ _ _)

private theorem pinAvoid_term (hu : U ⊆ M.side) (W : Finset V) (x : V) :
    M.full.markBlock U W * M.exterior U *
        M.full.corrIn (M.both (M.side \ U) (M.side \ U)) x (M.flip x) ≤
      M.full.vacancy Finset.univ W U * M.full.corrIn (Finset.univ \ U) x (M.flip x) +
      (M.full.markBlock U W * M.exterior U - M.full.vacancy Finset.univ W U) *
        M.pairValue x (M.flip x) := by
  have hd : M.full.vacancy Finset.univ W U ≤ M.full.markBlock U W * M.exterior U :=
    mul_le_mul_of_nonneg_left (M.exterior_lower hu) (M.full.markBlock_nonneg _ _)
  have hle := M.full.corrIn_le_corr (M.both_subset_sdiff hu) x (M.flip x)
  have hle' : M.full.corrIn (M.both (M.side \ U) (M.side \ U)) x (M.flip x) ≤
      M.full.corrIn (Finset.univ \ U) x (M.flip x) := by
    by_cases hh : x ∈ Finset.univ \ U ∧ M.flip x ∈ Finset.univ \ U
    · simpa only [Graph.corrIn, ite_eq_left hh] using hle
    · have hn : ¬(x ∈ M.both (M.side \ U) (M.side \ U) ∧
          M.flip x ∈ M.both (M.side \ U) (M.side \ U)) :=
        fun hg => hh ⟨M.both_subset_sdiff hu hg.1, M.both_subset_sdiff hu hg.2⟩
      simp only [Graph.corrIn, ite_eq_right hn, ite_eq_right hh, le_refl]
  have hle'' : M.full.corrIn (M.both (M.side \ U) (M.side \ U)) x (M.flip x) ≤
      M.pairValue x (M.flip x) := M.full.corrIn_le_corr (Finset.subset_univ _) _ _
  linarith only [mul_le_mul_of_nonneg_left hle' (M.full.vacancy_nonneg Finset.univ W U),
    mul_le_mul_of_nonneg_left hle'' (sub_nonneg.mpr hd)]

/-- Avoidance in the pinned folded law is controlled by ordinary avoidance,
up to the chance that an ordinary mark reaches the plane. -/
theorem pinAvoid_le (hw : W ⊆ M.side) (hx : x ∈ M.side) :
    M.pinAvoid W x ≤ M.full.survival Finset.univ W x (M.flip x) +
      M.pairValue x (M.flip x) * (2 * ∑ w ∈ W, M.pairValue w (M.flip w)) := by
  rw [M.pinAvoid_eq hw hx]
  apply le_trans (Finset.sum_le_sum (fun U hU =>
    M.pinAvoid_term (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1) W x))
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, ← M.attach_avoid hw,
    mul_comm _ (M.pairValue _ _)]
  refine add_le_add (sub_nonneg.mp (M.survival_restricted_gap W x x).1)
    (mul_le_mul_of_nonneg_left ?_ (M.full.corr_nonneg _ _ _))
  refine le_trans ?_ (M.escape_le hw)
  refine sub_le_sub ?_ le_rfl
  exact (M.attach_mono (G := fun _ => 1) (fun _ => by split <;> norm_num)).trans_eq M.attach_one

/-- Moving the opposite-side endpoint uses reflection Cauchy–Schwarz only
on the restricted event. -/
theorem survival_move (hw : W ⊆ M.side) (hx : x ∈ M.side)
    (hy : y ∈ M.side) {z : V} (hz : z ∈ M.side) :
    |M.full.survival Finset.univ W x (M.flip y) -
       M.full.survival Finset.univ W x (M.flip z)| ≤
      Real.sqrt (M.pairValue x (M.flip x) * (M.pairValue y (M.flip y) +
        M.pairValue z (M.flip z) - 2 * M.pairValue y (M.flip z))) +
        (M.pairValue x (M.flip y) + M.pairValue x (M.flip z)) *
          (2 * ∑ w ∈ W, M.pairValue w (M.flip w)) := by
  have hy' := M.survival_restricted_gap W x y
  have hz' := M.survival_restricted_gap W x z
  have hmov := M.restricted_move hw hx hy hz
  have he := Real.le_sqrt_of_sq_le hmov
  have he' := Real.le_sqrt_of_sq_le ((neg_sq _).trans_le hmov)
  have hsum : 0 ≤ M.pairValue x (M.flip y) + M.pairValue x (M.flip z) :=
    add_nonneg (M.full.corr_nonneg _ _ _) (M.full.corr_nonneg _ _ _)
  apply (abs_le.mpr ?_).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (M.escape_le hw) hsum) _)
  constructor <;> linarith only [hy'.1, hy'.2, hz'.1, hz'.2, he, he',
    mul_nonneg (show 0 ≤ M.pairValue x (M.flip y) from M.full.corr_nonneg _ _ _) (M.escape_nonneg W),
    mul_nonneg (show 0 ≤ M.pairValue x (M.flip z) from M.full.corr_nonneg _ _ _) (M.escape_nonneg W)]

end FoldedGraph
end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
end
