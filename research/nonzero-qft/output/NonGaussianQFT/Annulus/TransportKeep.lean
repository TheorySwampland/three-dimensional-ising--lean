module

public import NonGaussianQFT.Annulus.Block
public import NonGaussianQFT.Annulus.TransportCount

/-! Transport of a block of marks. At shell `l` the change of the
avoidance factor is weighted by the original prefix up to `l`. Subsequent
factors lie in the unit interval and may be discarded. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Grid

theorem block_keep_translate (ν : CriticalState) (x z : Site) (r : ℕ → ℕ) (j : ℕ)
    (K : Finset Site) :
    (block ν x r j).keep (translate z K) = (block ν (x - z) r j).keep K := by
  have hc (k : ℕ) : count ν x k (translate z K) = count ν (x - z) k K := by
    simpa only [sub_add_cancel] using count_translate ν z (x - z) k K
  induction j with
  | zero => rw [block_keep_zero, block_keep_zero]
  | succ j ih => rw [block_keep_succ, block_keep_succ, ih, step_keep, step_keep, hc]

/-- Bring a displaced source label back to the anchor by translating both
the far endpoint and the center of every shell. -/
theorem block_long_translate (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
    (x b z : Site) (r : ℕ → ℕ) (j : ℕ) :
    (block ν x r j).long (x + z) b = (block ν (x - z) r j).long x (b - z) := by
  simpa only [Mark.long, sub_add_cancel, block_keep_translate] using
    (sourceLimit_translate ν h x (b - z) z (block ν x r j).localObs_keep).symm

private def visitCost (ν : CriticalState) (x z : Site) (r : ℕ) (m : Mark) : Obs :=
  fun K => shiftCost ν z r * ∑ w ∈ translate x (box (4 * r)), m.keep K * visits w K

private theorem visitCost_local (ν : CriticalState) (x z : Site) (r : ℕ) (m : Mark) :
    LocalObs (visitCost ν x z r m) :=
  (LocalObs.sum _ (fun w K => m.keep K * visits w K) fun w _ =>
    m.localObs_keep.mul (LocalObs.visits w)).const_mul _

private theorem abs_keep_sub_le_visitCost (ν : CriticalState) (x z : Site) (r : ℕ → ℕ) (j : ℕ)
    (hr : ∀ l < j, 0 < r l) (hz : ∀ l < j, latticeRadius z ≤ r l) (K : Finset Site) :
    |(block ν (x - z) r j).keep K - (block ν x r j).keep K| ≤
      ∑ l ∈ Finset.range j, visitCost ν x z (r l) (block ν x r l) K := by
  induction j with
  | zero => rw [block_keep_zero, block_keep_zero]; simp
  | succ j ih =>
    rw [block_keep_succ, block_keep_succ, Finset.sum_range_succ]
    refine (abs_sub_le _ ((block ν x r j).keep K * (step ν (x - z) (r j)).keep K) _).trans
      (add_le_add ?_ ?_)
    · rw [← sub_mul, abs_mul, abs_of_nonneg (Mark.keep_nonneg _ _)]
      refine (mul_le_of_le_one_right (abs_nonneg _) (Mark.keep_le_one _ _)).trans ?_
      exact ih (fun l hl => hr l (Nat.lt_succ_of_lt hl)) (fun l hl => hz l (Nat.lt_succ_of_lt hl))
    · rw [← mul_sub, abs_mul, abs_of_nonneg (Mark.keep_nonneg _ _)]
      have hc := (abs_step_keep_sub_le ν (x - z) x (r j) K).trans
        (abs_count_sub_le_visits ν x z (r j) (hr j j.lt_succ_self) (hz j j.lt_succ_self) K)
      refine (mul_le_mul_of_nonneg_left hc (Mark.keep_nonneg _ _)).trans_eq ?_
      rw [visitCost, ← Finset.mul_sum, mul_left_comm]

private theorem sourceLimit_visitCost (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
    (x b z : Site) (r : ℕ) (m : Mark) :
    sourceLimit x b (visitCost ν x z r m) =
      shiftCost ν z r * ∑ w ∈ translate x (box (4 * r)), m.first x b w := by
  let S := translate x (box (4 * r))
  let F (w : Site) (K : Finset Site) := m.keep K * visits w K
  have hF (w : Site) (_ : w ∈ S) : LocalObs (F w) := m.localObs_keep.mul (LocalObs.visits _)
  unfold visitCost
  rw [sourceLimit_const_mul ν h x b _ (LocalObs.sum S F hF),
    sourceLimit_sum ν h x b S F hF]
  rfl

/-- A shift of the block at fixed endpoints costs at most a sum of
one-site visits in the original prefix experiments. -/
theorem block_long_shift_le_visits (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
    (x b z : Site) (r : ℕ → ℕ) (j : ℕ) (hr : ∀ l < j, 0 < r l)
    (hz : ∀ l < j, latticeRadius z ≤ r l) :
    |(block ν (x - z) r j).long x b - (block ν x r j).long x b| ≤
      ∑ l ∈ Finset.range j, shiftCost ν z (r l) *
        ∑ w ∈ translate x (box (4 * r l)), (block ν x r l).first x b w := by
  let F (l : ℕ) := visitCost ν x z (r l) (block ν x r l)
  have hF (l : ℕ) (_ : l ∈ Finset.range j) : LocalObs (F l) := visitCost_local _ _ _ _ _
  refine (abs_sourceLimit_sub_le ν h x b (block ν (x - z) r j).localObs_keep
    (block ν x r j).localObs_keep (LocalObs.sum (Finset.range j) F hF)
    (abs_keep_sub_le_visitCost ν x z r j hr hz)).trans_eq ?_
  rw [sourceLimit_sum ν h x b _ F hF]
  exact Finset.sum_congr rfl fun l _ => sourceLimit_visitCost ν h x b z (r l) _

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
