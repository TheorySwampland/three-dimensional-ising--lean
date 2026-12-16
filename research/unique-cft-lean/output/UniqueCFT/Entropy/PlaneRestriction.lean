module

public import UniqueCFT.Entropy.MatrixRestriction
public import UniqueCFT.Entropy.Mutual.Plane

/-! Restrict a product domination estimate from two larger spin regions
to any two subregions with the same constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual

open Matrix MeasureTheory

private theorem traceRight_reindex_prod {A B S T : Type*} [Fintype B] [Fintype T]
    (e : A ≃ S) (f : B ≃ T) (ρ : Matrix (A × B) (A × B) ℝ) :
    traceRight (Matrix.reindex (e.prodCongr f) (e.prodCongr f) ρ) =
      Matrix.reindex e e (traceRight ρ) := by
  ext i j
  exact f.symm.sum_comp (fun b => ρ (e.symm i, b) (e.symm j, b))

private theorem reindex_twice {A B S : Type*} (e : A ≃ B) (f : B ≃ S)
    (ρ : Matrix A A ℝ) :
    Matrix.reindex f f (Matrix.reindex e e ρ) = Matrix.reindex (e.trans f) (e.trans f) ρ :=
  rfl

variable {ι : Type*} [DecidableEq ι] {T U V U' V' : Finset ι}
    {ν : ProbabilityMeasure (ι → Bool)} {C : ℝ}

/-- Split a pattern into a chosen subset and its remainder. -/
def subsetSplit (hu : U' ⊆ U) : Pattern U ≃ Pattern U' × Pattern (U \ U') :=
  split disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hu)

/-- The retained and discarded coordinates can be split in either order. -/
private theorem restrict_reindex (hd : Disjoint U V) (hu : U' ⊆ U) (hv : V' ⊆ V)
    (ρ : Matrix (Pattern (U ∪ V)) (Pattern (U ∪ V)) ℝ)
    (ρ' : Matrix (Pattern (U' ∪ V')) (Pattern (U' ∪ V')) ℝ)
    (h : ∀ (K : Finset ι) (hK : Disjoint (U' ∪ V') K) (hU : U' ∪ V' ∪ K = U ∪ V),
      traceRight (Matrix.reindex (split hK hU) (split hK hU) ρ) = ρ') :
    restrictBoth (subsetSplit hu) (subsetSplit hv)
        (Matrix.reindex (split hd rfl) (split hd rfl) ρ) =
      Matrix.reindex (split (hd.mono hu hv) rfl) (split (hd.mono hu hv) rfl) ρ' := by
  let K := U \ U' ∪ V \ V'
  have hK : Disjoint (U' ∪ V') K := by
    apply Finset.disjoint_union_left.mpr
    exact ⟨Finset.disjoint_union_right.mpr ⟨disjoint_sdiff_self_right,
      hd.mono hu Finset.sdiff_subset⟩, Finset.disjoint_union_right.mpr
      ⟨hd.symm.mono hv Finset.sdiff_subset, disjoint_sdiff_self_right⟩⟩
  have hU : U' ∪ V' ∪ K = U ∪ V := by
    calc
      _ = (U' ∪ U \ U') ∪ (V' ∪ V \ V') := by unfold K; ac_rfl
      _ = _ := by rw [Finset.union_sdiff_of_subset hu, Finset.union_sdiff_of_subset hv]
  let e := split (hd.mono hu hv) rfl
  let f := split (hd.mono (Finset.sdiff_subset (t := U')) (Finset.sdiff_subset (t := V'))) rfl
  have he : (split hd rfl).trans (regroup (subsetSplit hu) (subsetSplit hv)) =
      (split hK hU).trans (e.prodCongr f) := Equiv.ext fun _ => rfl
  rw [restrictBoth, reindex_twice, he, ← reindex_twice, traceRight_reindex_prod, h K hK hU]

theorem restrictBoth_finiteJoint (ν : ProbabilityMeasure (ι → Bool)) (hd : Disjoint U V)
    (hu : U' ⊆ U) (hv : V' ⊆ V) (hUV : U ∪ V ⊆ T) :
    restrictBoth (subsetSplit hu) (subsetSplit hv) (finiteJoint ν T hd) =
      finiteJoint ν T (hd.mono hu hv) := by
  apply restrict_reindex hd hu hv
  intro K hK hU
  ext i j
  exact (reduction_marginal ν hK hU hUV i j).symm

theorem restrictBoth_localJoint (ν : ProbabilityMeasure (ι → Bool)) (hd : Disjoint U V)
    (hu : U' ⊆ U) (hv : V' ⊆ V) :
    restrictBoth (subsetSplit hu) (subsetSplit hv) (localJoint ν hd) =
      localJoint ν (hd.mono hu hv) :=
  restrict_reindex hd hu hv _ _ (fun _ hK hU => traceRight_localState ν hK hU)

theorem ProductBound.finiteJoint_mono {hd : Disjoint U V} (hu : U' ⊆ U) (hv : V' ⊆ V)
    (hUV : U ∪ V ⊆ T) (h : ProductBound (finiteJoint ν T hd) C) :
    ProductBound (finiteJoint ν T (hd.mono hu hv)) C := by
  rw [← restrictBoth_finiteJoint ν hd hu hv hUV]
  exact h.restrictBoth _ _

theorem ProductBound.localJoint_mono {hd : Disjoint U V} (hu : U' ⊆ U) (hv : V' ⊆ V)
    (h : ProductBound (localJoint ν hd) C) :
    ProductBound (localJoint ν (hd.mono hu hv)) C := by
  rw [← restrictBoth_localJoint ν hd hu hv]
  exact h.restrictBoth _ _

end UniqueCFT.Entropy.Mutual
end
