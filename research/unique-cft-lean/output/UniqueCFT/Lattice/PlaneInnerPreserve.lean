module

public import UniqueCFT.Lattice.PlaneInnerPatch
public import UniqueCFT.Entropy.MatrixPinch

/-! An interior update may read the measured record, but no updated
site belongs to it. This is exactly the matrix support test for a
measured trial. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Mutual QFTModel.Ising3D

theorem Patch.fixed_label {A L U : Finset PlaneSite} (s : Patch U)
    (hd : Disjoint A L) (hu : A ∪ L = U) (hl : Disjoint L s.sites)
    {x y : Pattern U} (h : (s.divide x).2 = (s.divide y).2) :
    (split hd hu x).2 = (split hd hu y).2 := by
  funext i
  have hi : (i : PlaneSite) ∈ U := hu ▸ Finset.mem_union_right A i.prop
  exact congrFun h ⟨i, Finset.mem_sdiff.mpr ⟨hi, Finset.disjoint_left.mp hl i.prop⟩⟩

theorem Pair.innerGenerator_preserves {p : Pair} (s : Patch p.first)
    (t : Patch p.second) (ν : CriticalState) {A L B R : Finset PlaneSite}
    (hl : Disjoint A L) (hu : A ∪ L = p.first)
    (hr : Disjoint B R) (hv : B ∪ R = p.second)
    (hs : Disjoint L s.sites) (ht : Disjoint R t.sites) :
    readPair (split hl hu) (split hr hv) (innerGenerator s t ν).matrix =
      (innerGenerator s t ν).matrix := by
  ext ⟨x,y⟩ ⟨x',y'⟩
  rw [readPair_apply, innerGenerator, Update.matrix_apply _ _
    (fun d i => (innerProb_pos s t ν d i).le) (sum_innerProb s t ν)]
  by_cases h : (innerSplit s t (x',y')).2 = (innerSplit s t (x,y)).2
  · exact ite_eq_left ⟨s.fixed_label hl hu hs (congrArg (fun d : s.Fixed × t.Fixed => d.1) h.symm),
      t.fixed_label hr hv ht (congrArg (fun d : s.Fixed × t.Fixed => d.2) h.symm)⟩
  rw [ite_eq_right h, ite_self]

theorem readOn_diagonal {U S L : Type*} [DecidableEq U] [DecidableEq L]
    (k : U ≃ S × L) (g : U → ℝ) :
    readOn k (Matrix.diagonal g) = Matrix.diagonal g := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [readOn_apply]
  simp [readOn_apply, h]

end UniqueCFT.StripWindow
end
