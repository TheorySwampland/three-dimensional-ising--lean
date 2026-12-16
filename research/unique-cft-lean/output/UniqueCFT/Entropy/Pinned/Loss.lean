module

public import UniqueCFT.Entropy.Pinned.Profile
public import UniqueCFT.Entropy.Partition.Measurement

/-! Measurement loss for a partition into four systems.

All terms use the same prior record. The environment is taken inside
the still unmeasured volume. The exact identity and the inequality allow
null measurement outcomes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pinned

open Matrix
open MeasureTheory Partition

variable {ι : Type*} [DecidableEq ι] (ν : ProbabilityMeasure (ι → Bool))
  {U Z E A B C : Finset ι}

/-- Information gained about `A` when the spins in `E` are read after `Z`. -/
def recordGain (U Z E A : Finset ι) :=
  profile ν U Z A - profile ν U (Z ∪ E) A

/-- Exact pure-state identity for a measured cut `E`, two wings `A,B`
and the remaining environment `C`. -/
theorem cut_identity (hz : Z ⊆ U) (he : E ⊆ U \ Z)
    (ha : Disjoint A (B ∪ C)) (hb : Disjoint B C) (hu : A ∪ (B ∪ C) = U \ (Z ∪ E)) :
    info (profile ν U) Z (A ∪ E) B - info (profile ν U) (Z ∪ E) A B =
      recordGain ν U Z E B + recordGain ν U Z E (B ∪ C) - recordGain ν U Z E C := by
  have hA : A ⊆ U \ (Z ∪ E) := hu ▸ Finset.subset_union_left
  have hB : B ⊆ U \ (Z ∪ E) := hu ▸ Finset.subset_union_left.trans Finset.subset_union_right
  have hbc : (U \ (Z ∪ E)) \ A = B ∪ C := by
    rw [← hu]
    ext i
    grind [Finset.disjoint_left]
  have hc : (U \ (Z ∪ E)) \ (A ∪ B) = C := by
    rw [← hu]
    ext i
    grind [Finset.disjoint_left]
  rw [(law ν U).cut_identity hz he hA hB, hbc, hc]
  rfl

theorem cut_loss (hz : Z ⊆ U) (he : E ⊆ U \ Z)
    (ha : Disjoint A (B ∪ C)) (hu : A ∪ (B ∪ C) = U \ (Z ∪ E)) :
    info (profile ν U) Z (A ∪ E) B - info (profile ν U) (Z ∪ E) A B ≤
      2 * info (profile ν U) Z E (B ∪ C) := by
  have hA : A ⊆ U \ (Z ∪ E) := hu ▸ Finset.subset_union_left
  have hB : B ⊆ U \ (Z ∪ E) := hu ▸ Finset.subset_union_left.trans Finset.subset_union_right
  have hbc : (U \ (Z ∪ E)) \ A = B ∪ C := by
    rw [← hu]
    ext i
    grind [Finset.disjoint_left]
  have h := (law ν U).cut hz he hA hB (ha.mono_right Finset.subset_union_left)
  rw [hbc, add_comm] at h
  exact sub_le_iff_le_add.mpr h

/-- The cost of measuring a separate external system only involves its
information with the opposite wing. -/
theorem external_loss (hz : Z ⊆ U) (he : E ⊆ U \ Z)
    (ha : A ⊆ U \ (Z ∪ E)) (hb : B ⊆ U \ (Z ∪ E)) :
    info (profile ν U) Z A B ≤
      info (profile ν U) (Z ∪ E) A B + info (profile ν U) Z E B :=
  (law ν U).exterior hz he ha hb

end UniqueCFT.Entropy.Pinned
end
