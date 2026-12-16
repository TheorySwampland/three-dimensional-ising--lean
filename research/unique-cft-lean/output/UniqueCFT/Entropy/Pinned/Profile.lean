module

public import UniqueCFT.Entropy.Pinned.Measurement
public import UniqueCFT.Entropy.Partition.Law

/-! Entropy after reading a finite spin record.

The record is never used as quantum side information. Each positive
branch carries its own pure square-root state on the remaining volume,
and all entropy expressions are averaged with the actual outcome law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pinned

open Matrix
open MeasureTheory

variable {ι : Type*} [DecidableEq ι] (ν : ProbabilityMeasure (ι → Bool))
  {U Z E A B : Finset ι}

/-- Average entropy of the unmeasured sites of `A` in the volume `U`
after the spin pattern in `Z` has been read. -/
def profile (U Z A : Finset ι) := ∑ p : Pattern Z,
  weight ν p * finiteEntropy (PinnedLaw ν p) (U \ Z) (A ∩ (U \ Z))

theorem profile_of_subset (ha : A ⊆ U \ Z) :
    profile ν U Z A =
      ∑ p : Pattern Z, weight ν p * finiteEntropy (PinnedLaw ν p) (U \ Z) A := by
  simp only [profile, Finset.inter_eq_left.mpr ha]

@[simp] theorem profile_empty (U Z : Finset ι) : profile ν U Z ∅ = 0 := by
  simp [profile]

theorem profile_unpinned (ha : A ⊆ U) :
    profile ν U ∅ A = finiteEntropy ν U A := by
  have h : A ⊆ U \ ∅ := by simpa using ha
  rw [profile_of_subset ν h]
  simp only [pinned_empty, Finset.sdiff_empty, ← Finset.sum_mul, sum_weight, one_mul]

theorem profile_pure (U Z : Finset ι) : PureOn (profile ν U Z) (U \ Z) := by
  intro A B hd hu
  have ha : A ⊆ U \ Z := hu ▸ Finset.subset_union_left
  have hb : B ⊆ U \ Z := hu ▸ Finset.subset_union_right
  rw [profile_of_subset ν ha, profile_of_subset ν hb]
  exact Finset.sum_congr rfl fun p _ => congrArg (weight ν p * ·)
    (finiteEntropy_pure (PinnedLaw ν p) _ A B hd hu)

theorem profile_submodular (U Z : Finset ι) : Submodular (profile ν U Z) := by
  intro A B
  simp only [profile, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
    (finite_inter_submodular (PinnedLaw ν p) (U \ Z) A B) (weight_nonneg ν p)

/-- Splitting a record and reading the two patterns in sequence gives
exactly the same average. -/
theorem profile_union (he : E ⊆ U \ Z) (ha : A ⊆ U \ (Z ∪ E)) :
    profile ν U (Z ∪ E) A = ∑ p : Pattern Z, weight ν p *
      ∑ e : Pattern E, weight (PinnedLaw ν p) e *
        finiteEntropy (PinnedLaw (PinnedLaw ν p) e) ((U \ Z) \ E) A := by
  have hd := (Finset.subset_sdiff.mp he).2.symm
  have hu : (U \ Z) \ E = U \ (Z ∪ E) := by
    rw [Finset.sdiff_sdiff_left', Finset.sdiff_union_distrib]
  rw [profile_of_subset ν ha, ← (split hd rfl).symm.sum_comp, Fintype.sum_prod_type]
  simp only [weight_split, pinned_pinned ν hd rfl, hu, Finset.mul_sum, mul_assoc]

theorem profile_drop (he : E ⊆ U \ Z) (ha : A ⊆ U \ (Z ∪ E)) :
    profile ν U Z A - profile ν U (Z ∪ E) A =
      ∑ p : Pattern Z, weight ν p * gain (PinnedLaw ν p) (U \ Z) E A := by
  have ha' := ha.trans (Finset.sdiff_subset_sdiff_right U Finset.subset_union_left)
  rw [profile_of_subset ν ha', profile_union ν he ha]
  simp only [gain, mul_sub, Finset.sum_sub_distrib]

theorem info_eq_average (ha : A ⊆ U \ Z) (hb : B ⊆ U \ Z) :
    Partition.info (profile ν U) Z A B = ∑ p : Pattern Z, weight ν p *
      cmi (finiteEntropy (PinnedLaw ν p) (U \ Z)) A ∅ B := by
  simp only [Partition.info, cmi, Finset.union_empty, Finset.empty_union, profile_empty,
    finiteEntropy_empty, sub_zero]
  rw [profile_of_subset ν ha, profile_of_subset ν hb, profile_of_subset ν (Finset.union_subset ha hb)]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]

theorem info_unpinned (ha : A ⊆ U) (hb : B ⊆ U) :
    Partition.info (profile ν U) ∅ A B = cmi (finiteEntropy ν U) A ∅ B := by
  simp only [Partition.info, cmi, Finset.union_empty, Finset.empty_union, profile_empty,
    finiteEntropy_empty, profile_unpinned ν ha, profile_unpinned ν hb,
    profile_unpinned ν (Finset.union_subset ha hb)]

/-- The finite spin state satisfies all measurement laws, for arbitrary
prior records and without a full-support assumption. -/
theorem law (U : Finset ι) : Partition.Law U (profile ν U) where
  empty Z _ := profile_empty ν U Z
  pure Z _ := profile_pure ν U Z
  submodular Z _ := profile_submodular ν U Z
  gain_le := by
    intro Z E A _ he ha
    have ha' := ha.trans (Finset.sdiff_subset_sdiff_right U Finset.subset_union_left)
    rw [profile_drop ν he ha, info_eq_average ν he ha']
    rw [Finset.sdiff_union_distrib, ← Finset.sdiff_sdiff_left'] at ha
    exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
      (gain_le_cmi (PinnedLaw ν p) he ha) (weight_nonneg ν p)
  gain_mono := by
    intro Z E A B _ he hab hb
    rw [profile_drop ν he (hab.trans hb), profile_drop ν he hb]
    rw [Finset.sdiff_union_distrib, ← Finset.sdiff_sdiff_left'] at hb
    exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
      (gain_mono_region (PinnedLaw ν p) he hab hb) (weight_nonneg ν p)

end UniqueCFT.Entropy.Pinned
end
