module

public import UniqueCFT.Lattice.Report.Arc.Ratio

/-! The ordered density is already in normal form. All changes
outside the root vanish identically, even on a noncanonical radial
vector. A represented perturbation therefore differs from its
ordered density by a rapidly localized zero insertion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Projection
open Radial (Weight Space density past ordinal)
open scoped TensorProduct Classical

variable {Y A : Type} [CommRing A] [Algebra ℝ A] [Fintype Y]

private theorem flat (w : Weight) (a : Y) (q : Space Y) (x : Site → Y) (hx : x 0 = a) :
    density w a x q = 0 := by
  rw [density,hx,sub_self]
  rfl

omit [Fintype Y] in
private theorem past_update (a : Y) (x : Site → Y) (b : Y) :
    past a (Function.update (past a x) 0 b) = past a x := by
  funext k
  by_cases h : ordinal k < 0
  · have hk : k ≠ 0 := by rintro rfl; exact lt_irrefl _ h
    rw [past,ite_eq_left h,Function.update_of_ne hk]
  rw [past,ite_eq_right h,past,ite_eq_right h]

private theorem root_zero (w : Weight) (a : Y) (q : Space Y) (x : Site → Y) :
    orderedChange a (root w a q).val 0 x = density w a x q := by
  have he : earlier a 0 x = past a x := rfl
  rw [orderedChange,he,root_apply,root_apply,flat w a q _
    (show past a x 0 = a from ite_eq_right (lt_irrefl _)),sub_zero]
  rw [density,Function.update_self,past_update]
  rfl

private theorem root_away (w : Weight) (a : Y) (q : Space Y) (x : Site → Y)
    {j : Site} (hj : j ≠ 0) : orderedChange a (root w a q).val j x = 0 := by
  let y := earlier a j x
  let z := Function.update y j (x j)
  have he : z 0 = y 0 := Function.update_of_ne hj.symm _ _
  change density w a z q - density w a y q = 0
  rcases le_or_gt (ordinal j) 0 with h|h
  · have hy : y 0 = a := ite_eq_right (not_lt_of_ge h)
    rw [flat w a q z (he.trans hy),flat w a q y hy,sub_zero]
  have hp : past a z = past a y := by
    funext k
    by_cases hk : k = j
    · subst k
      unfold past
      split
      · next ht => exact (h.not_gt ht).elim
      rfl
    have hz : z k = y k := Function.update_of_ne hk _ _
    rw [past,past,hz]
  rw [density,density,hp,he,sub_self]

theorem root_ordered (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) :
    OrderedRatio w a ((root w a).baseChange A q) q := by
  intro l x
  rw [coefficient_baseChange]
  have hz : shift 0 x = x := funext fun j => congrArg x (zero_add j)
  let f (j : Site) := (orderedChange a (root w a (coefficient l q)).val j ∘ shift (-j)) x
  have hh : HasSum f (∑ j ∈ ({0} : Finset Site), f j) :=
    hasSum_sum_of_ne_finset_zero (fun j hj => root_away w a _ _ (by simpa using hj))
  rw [Finset.sum_singleton,show f 0 = density w a x (coefficient l q) by
    rw [show f 0 = orderedChange a (root w a (coefficient l q)).val 0 (shift (-0) x) from rfl,
      neg_zero,hz,root_zero]] at hh
  exact hh

theorem OrderedRatio.gap {a : Y} {w : Weight} {V : Local A Y} {q : A ⊗[ℝ] Space Y}
    (h : OrderedRatio w a V q) :
    RapidZero a (V - (root w a).baseChange A q) :=
  h.sub (root_ordered w a q)

end UniqueCFT.Report.Arc
end
