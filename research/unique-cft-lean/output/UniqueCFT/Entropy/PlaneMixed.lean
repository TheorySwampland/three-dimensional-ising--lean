module

public import UniqueCFT.Entropy.MatrixMixed
public import UniqueCFT.Entropy.PlaneRecord
public import UniqueCFT.Entropy.PlaneProfile
import Mathlib.Tactic.Ring

/-!
# Two quantum regions with separate classical records

The records on the two sides are kept in distinct registers. Their joint
information is computed by an actual partially measured matrix. A
four-term identity recovers information conditioned on both records.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open Matrix MeasureTheory

variable {ι : Type*} [DecidableEq ι] (ν : ProbabilityMeasure (ι → Bool))
    {A B L R N : Finset ι}

/-- Shannon entropy of a finite spin record. -/
def recordEntropy (L : Finset ι) : ℝ :=
  entropy (Matrix.diagonal (fun p : Pattern L => weight ν p))

/-- Entropy of a quantum region with a distinct spin record. -/
def mixedEntropy (A L : Finset ι) : ℝ :=
  recordEntropy ν L + Pinned.regionProfile ν L A

/-- Mutual information of two systems each containing a quantum region
and a classical record. The matrix identification is given below. -/
def mixedInfo (A L B R : Finset ι) : ℝ :=
  mixedEntropy ν A L + mixedEntropy ν B R - mixedEntropy ν (A ∪ B) (L ∪ R)

namespace Mutual

/-- The joint state on the two composite systems, with only the spin
coordinates L and R read in their coordinate bases. -/
def mixedJoint (ha : Disjoint A L) (hb : Disjoint B R) (hd : Disjoint (A ∪ L) (B ∪ R)) :=
  readPair (split ha rfl) (split hb rfl) (localJoint ν hd)

theorem mixedJoint_posSemidef (ha : Disjoint A L) (hb : Disjoint B R)
    (hd : Disjoint (A ∪ L) (B ∪ R)) : (mixedJoint ν ha hb hd).PosSemidef :=
  readPair_posSemidef _ _ (localJoint_posSemidef ν hd)

@[simp] theorem trace_mixedJoint (ha : Disjoint A L) (hb : Disjoint B R)
    (hd : Disjoint (A ∪ L) (B ∪ R)) : (mixedJoint ν ha hb hd).trace = 1 :=
  (trace_readPair _ _ _).trans (trace_localJoint ν hd)

theorem entropy_readOn_localState (hd : Disjoint A L) (he : A ∪ L = N) :
    entropy (readOn (split hd he) (localState ν N)) = mixedEntropy ν A L := by
  subst N
  rw [readOn, entropy_reindex, ← localJoint, readRight_localJoint,
    Pinned.entropy_register (fun _ => localState_posSemidef _ _)
      (fun _ => localState_trace _ _) (weight_nonneg ν)]
  rw [mixedEntropy, Pinned.regionProfile, Finset.sdiff_eq_self_of_disjoint hd]
  rfl

private theorem readPair_localJoint (ha : Disjoint A L) (hb : Disjoint B R)
    (hd : Disjoint (A ∪ L) (B ∪ R)) (hlr : Disjoint L R) (hz : Disjoint (A ∪ B) (L ∪ R))
    (he : A ∪ B ∪ (L ∪ R) = A ∪ L ∪ (B ∪ R)) :
    mixedJoint ν ha hb hd = Matrix.reindex (split hd rfl) (split hd rfl)
      (readOn (split hz he) (localState ν (A ∪ L ∪ (B ∪ R)))) := by
  ext i j
  obtain ⟨x, rfl⟩ := (split hd rfl).surjective i
  obtain ⟨y, rfl⟩ := (split hd rfl).surjective j
  simp only [mixedJoint, localJoint, readPair, readOn_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply]
  have hh : (split hlr rfl) ((split hz he x).2) = (split hlr rfl) ((split hz he y).2) ↔
      (split hz he x).2 = (split hz he y).2 := (split hlr rfl).apply_eq_iff_eq
  exact if_congr hh rfl rfl

theorem info_mixedJoint (ha : Disjoint A L) (hb : Disjoint B R)
    (hd : Disjoint (A ∪ L) (B ∪ R)) :
    info (mixedJoint ν ha hb hd) = mixedInfo ν A L B R := by
  have hlr : Disjoint L R :=
    hd.mono Finset.subset_union_right Finset.subset_union_right
  have hz : Disjoint (A ∪ B) (L ∪ R) := by
    apply Finset.disjoint_union_left.mpr
    exact ⟨Finset.disjoint_union_right.mpr ⟨ha,
      hd.mono Finset.subset_union_left Finset.subset_union_right⟩,
      Finset.disjoint_union_right.mpr
        ⟨hd.symm.mono Finset.subset_union_left Finset.subset_union_right, hb⟩⟩
  have he : A ∪ B ∪ (L ∪ R) = A ∪ L ∪ (B ∪ R) := by ac_rfl
  have ht : entropy (mixedJoint ν ha hb hd) = mixedEntropy ν (A ∪ B) (L ∪ R) := by
    rw [readPair_localJoint ν ha hb hd hlr hz he, entropy_reindex, entropy_readOn_localState]
  rw [info, ht, mixedJoint, traceRight_readPair, traceLeft_readPair, traceRight_localJoint,
    traceLeft_localJoint, entropy_readOn_localState, entropy_readOn_localState, mixedInfo]

theorem mixedInfo_le_log (ha : Disjoint A L) (hb : Disjoint B R)
    (hd : Disjoint (A ∪ L) (B ∪ R)) {C : ℝ} (h : ProductBound (localJoint ν hd) C) :
    mixedInfo ν A L B R ≤ Real.log C := by
  rw [← info_mixedJoint ν ha hb hd]
  exact (h.readPair _ _).info_le (mixedJoint_posSemidef ν ha hb hd) (trace_mixedJoint ν ha hb hd)

end Mutual

/-- Conditioning on records placed on opposite sides costs four
unconditioned mixed mutual informations. -/
theorem info_joint_record (A L B R : Finset ι) :
    Partition.info (Pinned.regionProfile ν) (L ∪ R) A B =
      mixedInfo ν A L B R - mixedInfo ν A L ∅ R -
        mixedInfo ν ∅ L B R + mixedInfo ν ∅ L ∅ R := by
  simp only [Partition.info, cmi, mixedInfo, mixedEntropy, Finset.union_empty, Finset.empty_union,
    Pinned.regionProfile_empty]
  ring

/-- The same cancellation when the second endpoint is itself measured. -/
theorem gain_joint_record (A L B R : Finset ι) :
    Pinned.regionProfile ν (L ∪ R) A - Pinned.regionProfile ν ((L ∪ R) ∪ B) A =
      mixedInfo ν A L ∅ (R ∪ B) - mixedInfo ν A L ∅ R -
        mixedInfo ν ∅ L ∅ (R ∪ B) + mixedInfo ν ∅ L ∅ R := by
  simp only [mixedInfo, mixedEntropy, Finset.union_empty,
    Pinned.regionProfile_empty, Finset.union_assoc]
  ring

end UniqueCFT.Entropy
end
