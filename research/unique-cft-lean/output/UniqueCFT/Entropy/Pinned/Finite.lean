module

public import UniqueCFT.Entropy.Mutual.Plane

/-! Submodularity for a pure state on a finite spin volume.
Outside sites are ignored so the resulting function is submodular
on all finite sets, even after removing a measured region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pinned

open Matrix
open MeasureTheory

variable {ι : Type*} [DecidableEq ι] (ν : ProbabilityMeasure (ι → Bool))
  {U A B : Finset ι}

private theorem right_reduction {X Y Z : Finset ι} (hd : Disjoint X Y) (hu : X ∪ Y = Z)
    (hz : Z ⊆ U) :
    traceRight (Matrix.reindex (split hd hu) (split hd hu) (reduction ν Z (U \ Z))) =
      reduction ν X (U \ X) := by
  subst Z
  exact Mutual.traceRight_finiteJoint ν U hd hz

theorem left_reduction {X Y Z : Finset ι} (hd : Disjoint X Y) (hu : X ∪ Y = Z)
    (hz : Z ⊆ U) :
    traceLeft (Matrix.reindex (split hd hu) (split hd hu) (reduction ν Z (U \ Z))) =
      reduction ν Y (U \ Y) := by
  subst Z
  exact Mutual.traceLeft_finiteJoint ν U hd hz

theorem finite_submodular (ha : A ⊆ U) (hb : B ⊆ U) :
    finiteEntropy ν U (A ∩ B) + finiteEntropy ν U (A ∪ B) ≤
      finiteEntropy ν U A + finiteEntropy ν U B := by
  let X := A \ B
  let Y := A ∩ B
  let Z := B \ A
  have hXB : Disjoint X B := disjoint_sdiff_self_left
  have hAZ : Disjoint A Z := disjoint_sdiff_self_right
  have hXY := hXB.mono_right (show Y ⊆ B from Finset.inter_subset_right)
  have hYZ := hAZ.mono_left (show Y ⊆ A from Finset.inter_subset_left)
  have hXY' : X ∪ Y = A := Finset.sdiff_union_inter A B
  have hYZ' : Y ∪ Z = B := by
    rw [Finset.union_comm, show Y = B ∩ A from Finset.inter_comm _ _]
    exact Finset.sdiff_union_inter B A
  have hXB' : X ∪ B = A ∪ B := by
    rw [Finset.union_comm, Finset.union_comm A]
    exact Finset.union_sdiff_self_eq_union
  have hAZ' : A ∪ Z = A ∪ B := Finset.union_sdiff_self_eq_union
  let M := reduction ν (A ∪ B) (U \ (A ∪ B))
  let e := (split hXB hXB').trans ((Equiv.refl _).prodCongr (split hYZ hYZ'))
  let a := (Equiv.prodAssoc (Pattern X) (Pattern Y) (Pattern Z)).symm
  let R := Matrix.reindex e e M
  have hp : R.PosSemidef := (reduction_posSemidef ν _ _).submatrix e.symm
  have hR : traceLeft R =
      Matrix.reindex (split hYZ hYZ') (split hYZ hYZ') (reduction ν B (U \ B)) := by
    have hh := left_reduction ν hXB hXB' (Finset.union_subset ha hb)
    exact congrArg (Matrix.reindex (split hYZ hYZ') (split hYZ hYZ')) hh
  have hL : traceRight (Matrix.reindex a a R) =
      Matrix.reindex (split hXY hXY') (split hXY hXY') (reduction ν A (U \ A)) := by
    let f := (split hAZ hAZ').trans ((split hXY hXY').prodCongr (Equiv.refl _))
    have hef : e.trans a = f := Equiv.ext (fun _ => rfl)
    change traceRight (Matrix.reindex (e.trans a) (e.trans a) M) = _
    rw [hef]
    have hh := right_reduction ν hAZ hAZ' (Finset.union_subset ha hb)
    exact congrArg (Matrix.reindex (split hXY hXY') (split hXY hXY')) hh
  have hs := strong_subadditivity hp
  rw [hL, hR, right_reduction ν hYZ hYZ' hb, entropy_reindex, entropy_reindex,
    entropy_reindex, add_comm] at hs
  exact hs

theorem finite_inter_submodular (U : Finset ι) :
    Submodular fun A => finiteEntropy ν U (A ∩ U) := by
  intro A B
  have hi : A ∩ B ∩ U = A ∩ U ∩ (B ∩ U) := by ext; simp
  have hu : (A ∪ B) ∩ U = A ∩ U ∪ B ∩ U := by ext; simp; tauto
  simp only [hi, hu]
  exact finite_submodular ν Finset.inter_subset_right Finset.inter_subset_right

end UniqueCFT.Entropy.Pinned
end
