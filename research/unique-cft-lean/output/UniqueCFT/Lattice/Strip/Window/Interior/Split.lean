module

public import UniqueCFT.Lattice.Strip.Window.Single.Chart
public import UniqueCFT.Entropy.StatePattern

/-! Coordinates of the common single-copy square-root vector. The
companion record is grouped with the untouched complement in either
order. Both decompositions describe exactly the same physical pattern. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open Entropy QFTModel.Ising3D

variable {S T V : Finset PlaneSite}

abbrev Rest (V S T : Finset PlaneSite) := Pattern (V \ (S ∪ T))

def joint (h : Disjoint S T) (hs : S ⊆ V) (ht : T ⊆ V) : Pattern V ≃ Pattern S × Pattern T × Rest V S T :=
  splitThree h (disjoint_sdiff_self_right.mono_left Finset.subset_union_left)
    (disjoint_sdiff_self_right.mono_left Finset.subset_union_right)
    (Finset.union_sdiff_of_subset (Finset.union_subset hs ht))

def leftRest (h : Disjoint S T) (ht : T ⊆ V) : Pattern (V \ S) ≃ Pattern T × Rest V S T :=
  split (disjoint_sdiff_self_right.mono_left Finset.subset_union_right)
    (by have := Finset.disjoint_left.mp h; ext i; grind)

def rightRest (h : Disjoint S T) (hs : S ⊆ V) : Pattern (V \ T) ≃ Pattern S × Rest V S T :=
  split (disjoint_sdiff_self_right.mono_left Finset.subset_union_left)
    (by have := Finset.disjoint_left.mp h; ext i; grind)

variable (h : Disjoint S T) (hs : S ⊆ V) (ht : T ⊆ V)

theorem left_split (i : Pattern S) (j : Pattern T) (w : Rest V S T) :
    (Mutual.subsetSplit hs).symm (i, (leftRest h ht).symm (j,w)) =
      (joint h hs ht).symm (i,j,w) := by
  let z := (joint h hs ht).symm (i,j,w)
  let x := Mixing.extendSpin V z
  have hx : readPattern V x = z := by
    funext k
    simp [readPattern, x, Mixing.extendSpin, k.property]
  have h₁ : (readPattern S x, readPattern T x, readPattern (V \ (S ∪ T)) x) = (i,j,w) :=
    (congrArg (joint h hs ht) hx).trans ((joint h hs ht).apply_symm_apply _)
  have h₂ : leftRest h ht (readPattern (V \ S) x) = (j,w) := (Prod.mk.inj h₁).2
  have h₃ : Mutual.subsetSplit hs (readPattern V x) =
      (readPattern S x, readPattern (V \ S) x) := rfl
  rw [hx, (Prod.mk.inj h₁).1, (leftRest h ht).eq_symm_apply.mpr h₂] at h₃
  exact ((Mutual.subsetSplit hs).eq_symm_apply.mpr h₃).symm

theorem right_split (i : Pattern S) (j : Pattern T) (w : Rest V S T) :
    (Mutual.subsetSplit ht).symm (j, (rightRest h hs).symm (i,w)) =
      (joint h hs ht).symm (i,j,w) := by
  let z := (joint h hs ht).symm (i,j,w)
  let x := Mixing.extendSpin V z
  have hx : readPattern V x = z := by
    funext k
    simp [readPattern, x, Mixing.extendSpin, k.property]
  have h₁ : (readPattern S x, readPattern T x, readPattern (V \ (S ∪ T)) x) = (i,j,w) :=
    (congrArg (joint h hs ht) hx).trans ((joint h hs ht).apply_symm_apply _)
  have h₂ : rightRest h hs (readPattern (V \ T) x) = (i,w) :=
    Prod.ext (Prod.mk.inj h₁).1 (Prod.mk.inj (Prod.mk.inj h₁).2).2
  have h₃ : Mutual.subsetSplit ht (readPattern V x) =
      (readPattern T x, readPattern (V \ T) x) := rfl
  rw [hx, (Prod.mk.inj (Prod.mk.inj h₁).2).1, (rightRest h hs).eq_symm_apply.mpr h₂] at h₃
  exact ((Mutual.subsetSplit ht).eq_symm_apply.mpr h₃).symm

end UniqueCFT.StripWindow.Interior
end
