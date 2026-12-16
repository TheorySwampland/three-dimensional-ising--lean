module

public import UniqueCFT.Entropy.MatrixRecord
public import UniqueCFT.Entropy.Pinned.Measurement

/-!
# A region coupled to a spin record

Reading the second region keeps precisely the conditional branches of
the first. Any further disjoint record can be integrated out explicitly.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual

open Matrix MeasureTheory

variable {ι : Type*} [DecidableEq ι] (ν : ProbabilityMeasure (ι → Bool))
    (T : Finset ι) {U S E : Finset ι}

theorem readRight_finiteJoint (hd : Disjoint U S) (he : T \ (U ∪ S) = E)
    (u : Pattern U) (s : Pattern S) (u' : Pattern U) (s' : Pattern S) :
    readRight (finiteJoint ν T hd) (u, s) (u', s') =
      if s = s' then ∑ e : Pattern E,
        Real.sqrt (ν.toMeasure.real ((cylinder u ∩ cylinder s) ∩ cylinder e)) *
        Real.sqrt (ν.toMeasure.real ((cylinder u' ∩ cylinder s) ∩ cylinder e)) else 0 := by
  rw [readRight_apply]
  split
  · subst s' E
    simp only [finiteJoint, Matrix.reindex_apply, Matrix.submatrix_apply,
      reduction_apply, cylinder_split_symm]
  · rfl

theorem readRight_finiteJoint_blocks (hd : Disjoint U S) :
    readRight (finiteJoint ν T hd) =
      Matrix.blockDiagonal fun s : Pattern S => weight ν s • Pinned.branch ν T U s :=
  readRight_eq_blocks (Pinned.branch_block ν T hd)

/-- A further record is read only for the mixture formula, and is not
part of the final classical register. -/
theorem readRight_finiteJoint_average (hd : Disjoint U S) (he : E ⊆ T \ S)
    (hu : U ⊆ T \ (S ∪ E)) :
    readRight (finiteJoint ν T hd) = Matrix.blockDiagonal fun s : Pattern S =>
      ∑ e : Pattern E, weight ν ((split (Finset.subset_sdiff.mp he).2.symm rfl).symm (s, e)) •
        Pinned.branch ν T U ((split (Finset.subset_sdiff.mp he).2.symm rfl).symm (s, e)) := by
  rw [readRight_finiteJoint_blocks]
  apply congrArg Matrix.blockDiagonal
  funext s
  have hse : Disjoint S E := (Finset.subset_sdiff.mp he).2.symm
  have hs : (T \ S) \ E = T \ (S ∪ E) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [← hs] at hu
  have hb (e : Pattern E) :
      Pinned.branch ν T U ((split hse rfl).symm (s, e)) =
        Pinned.branch (PinnedLaw ν s) (T \ S) U e := by
    rw [Pinned.branch, Pinned.branch, pinned_pinned ν hse rfl, hs]
  simp only [hb, weight_split, mul_smul, ← Finset.smul_sum, Pinned.average_branch _ he hu]
  rfl

theorem info_readRight_finiteJoint (hd : Disjoint U S) (h : U ∪ S ⊆ T) :
    info (readRight (finiteJoint ν T hd)) = Pinned.gain ν T S U := by
  rw [info_readRight (M := Pinned.branch ν T U) (fun _ => reduction_posSemidef _ _ _)
    (fun _ => reduction_trace _ _ _) (weight_nonneg ν) (Pinned.branch_block ν T hd),
    traceRight_finiteJoint ν T hd h]
  rfl

theorem localJoint_record_block (hd : Disjoint U S) (s : Pattern S) (u v : Pattern U) :
    localJoint ν hd (u, s) (v, s) = weight ν s * localState (PinnedLaw ν s) U u v := by
  rw [weight_mul_localState_pinned ν hd.symm (Finset.union_comm S U),
    split_symm_swap hd rfl, split_symm_swap hd rfl]
  rfl

theorem readRight_localJoint (hd : Disjoint U S) :
    readRight (localJoint ν hd) = Matrix.blockDiagonal fun s : Pattern S =>
      weight ν s • localState (PinnedLaw ν s) U :=
  readRight_eq_blocks (localJoint_record_block ν hd)

theorem info_readRight_localJoint (hd : Disjoint U S) :
    info (readRight (localJoint ν hd)) = regionEntropy ν U -
      ∑ s : Pattern S, weight ν s * regionEntropy (PinnedLaw ν s) U := by
  rw [info_readRight (M := fun s : Pattern S => localState (PinnedLaw ν s) U)
    (fun _ => localState_posSemidef _ _) (fun _ => localState_trace _ _)
    (weight_nonneg ν) (localJoint_record_block ν hd), traceRight_localJoint]
  rfl

end UniqueCFT.Entropy.Mutual
end
