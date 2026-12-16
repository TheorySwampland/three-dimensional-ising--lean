module

public import UniqueCFT.Entropy.MatrixRecordRestriction
public import UniqueCFT.Entropy.PlaneRestriction
public import UniqueCFT.Entropy.PlaneRecord

/-! Restriction of a quantum endpoint and an observed strip.
A uniform trace test on a larger region controls the information gained
by reading the strip next to any subregion, with no size factor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [DecidableEq ι] {T U S U' S' : Finset ι}
    {ν : ProbabilityMeasure (ι → Bool)} {C δ : ℝ}

private theorem finiteJoint_eq_reindex {V : Finset ι} (hd : Disjoint U S) (he : U ∪ S = V) :
    finiteJoint ν T hd =
      Matrix.reindex (split hd he) (split hd he) (reduction ν V (T \ V)) := by
  subst V
  rfl

theorem finiteJoint_swap (ν : ProbabilityMeasure (ι → Bool)) (T : Finset ι)
    (hd : Disjoint U S) :
    finiteJoint ν T hd.symm =
      Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) (finiteJoint ν T hd) := by
  rw [finiteJoint_eq_reindex hd.symm (Finset.union_comm _ _)]
  ext ⟨x, u⟩ ⟨y, v⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, split_symm_swap hd rfl]
  rfl

theorem ProductBound.finiteJoint_swap {hd : Disjoint U S}
    (h : ProductBound (finiteJoint ν T hd) C) : ProductBound (finiteJoint ν T hd.symm) C := by
  rw [Mutual.finiteJoint_swap ν T hd]
  exact h.swap

theorem readRight_close_mono_both (ν : ProbabilityMeasure (ι → Bool)) (T : Finset ι)
    (hd : Disjoint U S) (hu : U' ⊆ U) (hs : S' ⊆ S) (hT : U ∪ S ⊆ T) (hδ : 0 ≤ δ)
    (hclose : let ρ := readRight (finiteJoint ν T hd)
              ∀ X, |((ρ - product ρ) * X).trace| ≤ δ * ‖X‖) :
    let ρ := readRight (finiteJoint ν T (hd.mono hu hs))
    ∀ X, |((ρ - product ρ) * X).trace| ≤ δ * ‖X‖ := by
  have h := restrictBoth_close (subsetSplit hu) (subsetSplit hs) hδ
    (ρ := readRight (finiteJoint ν T hd)) hclose
  rw [← readRight_restrictBoth, restrictBoth_finiteJoint ν hd hu hs hT] at h
  exact h

theorem readRight_close_mono (ν : ProbabilityMeasure (ι → Bool)) (T : Finset ι)
    (hd : Disjoint U S) (hu : U' ⊆ U) (hT : U ∪ S ⊆ T) (hδ : 0 ≤ δ)
    (hclose : let ρ := readRight (finiteJoint ν T hd)
              ∀ X, |((ρ - product ρ) * X).trace| ≤ δ * ‖X‖) :
    let ρ := readRight (finiteJoint ν T (hd.mono_left hu))
    ∀ X, |((ρ - product ρ) * X).trace| ≤ δ * ‖X‖ :=
  readRight_close_mono_both ν T hd hu (Finset.Subset.refl _) hT hδ hclose

theorem info_readRight_le_of_close {hd : Disjoint U S}
    (hb : ProductBound (finiteJoint ν T hd) C) (hδ : 0 ≤ δ)
    (hclose : let ρ := readRight (finiteJoint ν T hd)
              ∀ X, |((ρ - product ρ) * X).trace| ≤ δ * ‖X‖) :
    info (readRight (finiteJoint ν T hd)) ≤
      (5 + 2 * Real.sqrt C + C / 4) * δ ^ (1 / 4 : ℝ) :=
  hb.readRight.info_le_quarter (readRight_posSemidef (finiteJoint_posSemidef ν T hd))
    ((trace_readRight _).trans (trace_finiteJoint ν T hd)) hδ hclose

/-- A trace estimate on the full enlarged endpoint suffices for every
subregion. Product domination is only required on the smaller joint. -/
theorem gain_le_of_readRight_close (ν : ProbabilityMeasure (ι → Bool)) (T : Finset ι)
    (hd : Disjoint U S) (hu : U' ⊆ U) (hT : U ∪ S ⊆ T)
    (hb : ProductBound (finiteJoint ν T (hd.mono_left hu)) C) (hδ : 0 ≤ δ)
    (hclose : let ρ := readRight (finiteJoint ν T hd)
              ∀ X, |((ρ - product ρ) * X).trace| ≤ δ * ‖X‖) :
    Pinned.gain ν T S U' ≤ (5 + 2 * Real.sqrt C + C / 4) * δ ^ (1 / 4 : ℝ) := by
  have hsub : U' ∪ S ⊆ T :=
    (Finset.union_subset_union hu (Finset.Subset.refl _)).trans hT
  rw [← info_readRight_finiteJoint ν T (hd.mono_left hu) hsub]
  exact info_readRight_le_of_close hb hδ (readRight_close_mono ν T hd hu hT hδ hclose)

end UniqueCFT.Entropy.Mutual
end
