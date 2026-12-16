module

public import UniqueCFT.Entropy.Pinned.Copy
public import UniqueCFT.Entropy.Pinned.Finite
public import UniqueCFT.Entropy.Pinned.Holevo
public import UniqueCFT.Entropy.StatePinTrace

/-! Measurements of finite spin sets in a square-root state.

Conditioning the probability law and deleting the measured sites produces
the normalized quantum branch. Its weight recovers the corresponding
diagonal block, including outcomes of probability zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pinned

open Matrix
open MeasureTheory

variable {ι : Type*} [DecidableEq ι] (ν : ProbabilityMeasure (ι → Bool))
  {U E A B : Finset ι}

/-- State in a single measurement branch, with the record removed. -/
def branch (U A : Finset ι) (e : Pattern E) :=
  reduction (PinnedLaw ν e) A ((U \ E) \ A)

theorem branch_block (U : Finset ι) (hd : Disjoint A E)
    (e : Pattern E) (x y : Pattern A) :
    Mutual.finiteJoint ν U hd (x, e) (y, e) = weight ν e * branch ν U A e x y := by
  unfold branch
  rw [weight_mul_reduction_pinned ν U hd.symm (Finset.union_comm E A), split_symm_swap hd rfl,
    split_symm_swap hd rfl]
  rfl

theorem average_branch (he : E ⊆ U) (ha : A ⊆ U \ E) :
    ∑ e : Pattern E, weight ν e • branch ν U A e = reduction ν A (U \ A) := by
  obtain ⟨ha', hd⟩ := Finset.subset_sdiff.mp ha
  rw [← Mutual.traceRight_finiteJoint ν U hd (Finset.union_subset ha' he)]
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, traceRight_apply, branch_block]

/-- The information learned about `A` from the spin measurement in `E`. -/
def gain (U E A : Finset ι) := finiteEntropy ν U A -
  ∑ e : Pattern E, weight ν e * finiteEntropy (PinnedLaw ν e) (U \ E) A

theorem gain_le_cmi (he : E ⊆ U) (ha : A ⊆ U \ E) :
    gain ν U E A ≤ cmi (finiteEntropy ν U) E ∅ A := by
  obtain ⟨ha', hd⟩ := Finset.subset_sdiff.mp ha
  have hu := Finset.union_subset ha' he
  rw [cmi_symm, Mutual.cmi_finiteEntropy_eq_info ν U hd hu]
  have h := gain_le_info (Mutual.finiteJoint_posSemidef ν U hd)
    (M := branch ν U A) (fun _ => reduction_posSemidef _ _ _)
    (fun _ => reduction_trace _ _ _) (weight_nonneg ν) (branch_block ν U hd)
  rw [Mutual.traceRight_finiteJoint ν U hd hu] at h
  exact h

theorem gain_mono_region (he : E ⊆ U) (hab : A ⊆ B) (hb : B ⊆ U \ E) :
    gain ν U E A ≤ gain ν U E B := by
  let d := (show Disjoint (B \ A) A from disjoint_sdiff_self_left)
  let u := Finset.sdiff_union_of_subset hab
  let f := split d u
  let M (e : Pattern E) := Matrix.reindex f f (branch ν U B e)
  have hp (e : Pattern E) : (M e).PosSemidef :=
    (reduction_posSemidef _ _ _).submatrix f.symm
  have ht (e : Pattern E) : (M e).trace = 1 := by
    unfold M
    rw [trace_reindex, branch, reduction_trace]
  have hr (e : Pattern E) : traceLeft (M e) = branch ν U A e :=
    left_reduction (PinnedLaw ν e) d u hb
  have hm : ∑ e : Pattern E, weight ν e • M e =
      Matrix.reindex f f (reduction ν B (U \ B)) := by
    rw [← average_branch ν he hb]
    ext x y
    simp only [M, Matrix.sum_apply, Matrix.smul_apply, reindex_apply, submatrix_apply]
  have h := gain_mono hp ht (weight_nonneg ν)
  rw [hm, left_reduction ν d u (hb.trans Finset.sdiff_subset), entropy_reindex] at h
  simp only [hr, M, entropy_reindex] at h
  exact h

end UniqueCFT.Entropy.Pinned
end
