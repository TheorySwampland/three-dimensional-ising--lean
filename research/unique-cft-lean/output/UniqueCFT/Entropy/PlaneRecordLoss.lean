module

public import UniqueCFT.Entropy.PlaneRecordRestriction
public import UniqueCFT.Entropy.Pinned.Profile
public import UniqueCFT.Entropy.Partition.Measurement
import Mathlib.Tactic.Linarith

/-!
# Cost of deleting a common classical record

The change of conditional mutual information is bounded by the
measurement gain of the two endpoints together. A uniform trace bound
on the measured joint controls this gain branch by branch.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open MeasureTheory Mutual
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [DecidableEq ι] {T Z E A B : Finset ι}

theorem Partition.Law.abs_info_drop {S : Finset ι → Finset ι → ℝ} (h : Partition.Law T S)
    (hz : Z ⊆ T) (he : E ⊆ T \ Z) (ha : A ⊆ T \ (Z ∪ E)) (hb : B ⊆ T \ (Z ∪ E)) :
    |Partition.info S (Z ∪ E) A B - Partition.info S Z A B| ≤
      S Z (A ∪ B) - S (Z ∪ E) (A ∪ B) := by
  have hze := Finset.union_subset hz (he.trans Finset.sdiff_subset)
  have hab := Finset.union_subset ha hb
  rw [h.info_eq hze, h.info_eq hz, abs_le]
  constructor
  · linarith only [h.gain_mono hz he Finset.subset_union_left hab,
      h.gain_mono hz he Finset.subset_union_right hab]
  · linarith only [h.gain_nonneg hz he ha, h.gain_nonneg hz he hb]

namespace Pinned

variable (ν : ProbabilityMeasure (ι → Bool)) {C δ D : ℝ}

/-- A common gain bound on the positive branches passes to the average
without any factor counting records. -/
theorem profile_drop_le (he : E ⊆ T \ Z) (ha : A ⊆ T \ (Z ∪ E))
    (h : ∀ p : Pattern Z, 0 < weight ν p → gain (PinnedLaw ν p) (T \ Z) E A ≤ D) :
    profile ν T Z A - profile ν T (Z ∪ E) A ≤ D := by
  rw [profile_drop ν he ha]
  calc
    _ ≤ ∑ p : Pattern Z, weight ν p * D := by
      refine Finset.sum_le_sum fun p _ => ?_
      rcases (weight_nonneg ν p).eq_or_lt with hp | hp
      · rw [← hp, zero_mul, zero_mul]
      exact mul_le_mul_of_nonneg_left (h p hp) hp.le
    _ = D := by rw [← Finset.sum_mul, sum_weight, one_mul]

/-- Only the second endpoint is measured in the trace estimate. -/
theorem profile_drop_le_of_close (he : E ⊆ T \ Z) (ha : A ⊆ T \ (Z ∪ E))
    (hd : Disjoint A E) (hδ : 0 ≤ δ)
    (h : ∀ p : Pattern Z, 0 < weight ν p →
      let M := finiteJoint (PinnedLaw ν p) (T \ Z) hd
      ProductBound M C ∧ ∀ X, |((readRight M - product (readRight M)) * X).trace| ≤ δ * ‖X‖) :
    profile ν T Z A - profile ν T (Z ∪ E) A ≤
      (5 + 2 * Real.sqrt C + C / 4) * δ ^ (1 / 4 : ℝ) := by
  have hsub : A ∪ E ⊆ T \ Z := Finset.union_subset
    (ha.trans (Finset.sdiff_subset_sdiff_right _ Finset.subset_union_left)) he
  refine profile_drop_le ν he ha fun p hp => ?_
  rw [← info_readRight_finiteJoint (PinnedLaw ν p) (T \ Z) hd hsub]
  exact info_readRight_le_of_close (h p hp).1 hδ (h p hp).2

theorem abs_info_drop_le_of_close (hz : Z ⊆ T) (he : E ⊆ T \ Z)
    (ha : A ⊆ T \ (Z ∪ E)) (hb : B ⊆ T \ (Z ∪ E))
    (hd : Disjoint (A ∪ B) E) (hδ : 0 ≤ δ)
    (h : ∀ p : Pattern Z, 0 < weight ν p →
      let M := finiteJoint (PinnedLaw ν p) (T \ Z) hd
      ProductBound M C ∧ ∀ X, |((readRight M - product (readRight M)) * X).trace| ≤ δ * ‖X‖) :
    |Partition.info (profile ν T) (Z ∪ E) A B - Partition.info (profile ν T) Z A B| ≤
      (5 + 2 * Real.sqrt C + C / 4) * δ ^ (1 / 4 : ℝ) :=
  ((law ν T).abs_info_drop hz he ha hb).trans
    (profile_drop_le_of_close ν he (Finset.union_subset ha hb) hd hδ h)

end Pinned
end UniqueCFT.Entropy
end
