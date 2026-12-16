module

public import IsingI.Marked.Disclosure
import NonGaussianQFT.Current.SurvivalVisit

/-! Control the bad disclosures by ordinary two-vacuum hits. The residual
folded hit on this part still incurs its own uniformly bounded cost. -/

@[expose] public section
noncomputable section
namespace IsingI.BoxHit

open Classical ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E) {P U D B : Finset V}

private theorem reached_union_bound (P B : Finset V) (n m : State E) :
    (if ¬ Disjoint (g.reached (occupied n ∪ occupied m) P) B then (1 : ℝ) else 0) ≤
    ∑ w ∈ P, if ¬ Disjoint (g.root w n m) B then (1 : ℝ) else 0 := by
  split
  · rename_i h
    obtain ⟨x, hx, hxB⟩ := Finset.not_disjoint_iff.mp h
    obtain ⟨w, hw, hxw⟩ := g.mem_reached.mp hx
    have hh : ¬ Disjoint (g.root w n m) B := Finset.not_disjoint_iff.mpr ⟨x, hxw, hxB⟩
    exact le_trans (le_of_eq (ite_eq_left (α := ℝ) (t := 1) (e := 0) hh).symm)
      (Finset.single_le_sum (f := fun z => if ¬ Disjoint (g.root z n m) B then (1 : ℝ) else 0)
        (fun _ _ => by split <;> norm_num) hw)
  · exact Finset.sum_nonneg fun _ _ => by split <;> norm_num

/-- The ordinary weight of reaching the buffer from the marked set is
bounded by the sum of single-mark hit probabilities. -/
theorem vacancy_hit_le (hp : P ⊆ D) (B : Finset V) :
    (∑ U ∈ D.powerset with P ⊆ U,
      g.vacancy D P U * (if ¬ Disjoint U B then 1 else 0)) ≤
      ∑ w ∈ P, ordinaryHit g D w B := by
  rw [g.vacancy_eq_two hp (fun U => if ¬ Disjoint U B then 1 else 0)]
  unfold ordinaryHit
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  unfold Graph.two
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun n _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (reached_union_bound g P B n m)
    (mul_nonneg (g.mass_nonneg _ _ _) (g.mass_nonneg _ _ _))

variable (M : FoldedGraph V E)

/-- The folded weight of a disclosed set is at most its ordinary vacuum
weight in the positive half. Both comparisons are on the same record. -/
theorem exterior_le_vacancy (hu : U ⊆ M.side) (P : Finset V) :
    M.full.markBlock U P * M.exterior U ≤ M.full.vacancy M.side P U := by
  refine mul_le_mul_of_nonneg_left ?_ (M.full.markBlock_nonneg _ _)
  rw [sq]
  exact (M.exterior_upper hu).trans
    (mul_le_mul_of_nonneg_left (M.full.Z_sdiff_ratio_antitone hu (Finset.subset_univ _))
      (div_nonneg (M.full.Z_pos _).le (M.full.Z_pos _).le))

private theorem record_bound {x : V} {W : Finset V} {α β : ℝ}
    (hB : B ⊆ M.side) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hu : U ⊆ M.side)
    (hgood : B ⊆ M.side \ U → foldHit M (M.side \ U) W ≤
      α * M.full.corrIn (M.both (M.side \ U) (M.side \ U)) x (M.flip x))
    (hrough : foldHit M (M.side \ U) W ≤ β) (P : Finset V) :
    M.full.markBlock U P * M.exterior U * foldHit M (M.side \ U) W ≤
      α * (M.full.markBlock U P * M.exterior U *
        M.full.corrIn (M.both (M.side \ U) (M.side \ U)) x (M.flip x)) +
      β * (M.full.vacancy M.side P U * (if ¬ Disjoint U B then 1 else 0)) := by
  have hk := mul_nonneg (M.full.markBlock_nonneg U P) (M.exterior_nonneg U)
  by_cases hd : Disjoint U B
  · have hs : B ⊆ M.side \ U := fun _ hy =>
      Finset.mem_sdiff.mpr ⟨hB hy, Finset.disjoint_right.mp hd hy⟩
    simp only [hd, not_true_eq_false, ↓reduceIte, mul_zero, add_zero]
    exact (mul_le_mul_of_nonneg_left (hgood hs) hk).trans_eq (mul_left_comm _ _ _)
  · rw [ite_eq_left hd, mul_one]
    refine le_add_of_nonneg_of_le (mul_nonneg hα
      (mul_nonneg hk (M.full.corrIn_nonneg _ _ _))) ?_
    exact (mul_le_mul_of_nonneg_left hrough hk).trans
      ((mul_le_mul_of_nonneg_right (exterior_le_vacancy M hu P) hβ).trans_eq (mul_comm _ _))

/-- Marked comparison in a finite reflected graph. The good-record term
retains the original marked event. The error on the complement pays both
the coarse hit cost and the ordinary probability of a damaged buffer. -/
theorem marked_finite {x : V} {W : Finset V} {α β : ℝ}
    (hp : P ⊆ M.side) (hx : x ∈ M.side) (hB : B ⊆ M.side)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hgood : ∀ H ⊆ M.side, B ⊆ H → foldHit M H W ≤
      α * M.full.corrIn (M.both H H) x (M.flip x))
    (hrough : ∀ H ⊆ M.side, foldHit M H W ≤ β) :
    M.attach (fun A => if ¬ Disjoint A W ∧ Disjoint A P then 1 else 0) ≤
      α * M.pinAvoid P x + β * ∑ w ∈ P, ordinaryHit M.full M.side w B := by
  rw [hit_disclosure M hp]
  have h := Finset.sum_le_sum (s := M.side.powerset.filter fun U => P ⊆ U)
    fun U hU => record_bound M hB hα hβ
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1)
      (hgood (M.side \ U) Finset.sdiff_subset) (hrough _ Finset.sdiff_subset) P
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← M.pinAvoid_eq hp hx] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (vacancy_hit_le M.full hp B) hβ))

end IsingI.BoxHit
end
