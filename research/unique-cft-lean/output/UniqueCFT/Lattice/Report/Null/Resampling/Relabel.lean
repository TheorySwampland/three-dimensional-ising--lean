module

public import UniqueCFT.Lattice.Report.Null.Relabel

/-! Exact action on the letters of a box, including replacement
of one interior outcome and recentering at the replaced site. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Relabel

open QFTModel.Ising3D Instrument Radial
open Resampling (Word)
open Allowed (evaluation)
open scoped Classical

variable {Y : Type} (r : Relabel Y) {k : ℕ}

def index (k : ℕ) : Equiv.Perm ↥(box k) where
  toFun i := ⟨r.site i.val,(r.box_iff _ _).mpr i.property⟩
  invFun i := ⟨r.site.symm i.val,r.box_symm _ _ i.property⟩
  left_inv _ := Subtype.ext (Equiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (Equiv.apply_symm_apply _ _)

def word (k : ℕ) : Equiv.Perm (Word Y k) := Equiv.arrowCongr (r.index k) r.letter

theorem word_apply (z : Word Y k) (d : ↥(box k)) :
    r.word k z (r.index k d) = r.letter (z d) := by
  change r.letter (z ((r.index k).symm (r.index k d))) = _
  rw [Equiv.symm_apply_apply]

theorem word_update (z : Word Y k) (d : ↥(box k)) (c : Y) :
    r.word k (Function.update z d c) =
      Function.update (r.word k z) (r.index k d) (r.letter c) := by
  funext i
  obtain ⟨i,rfl⟩ := (r.index k).surjective i
  rw [word_apply]
  by_cases hi : i = d
  · rw [hi,Function.update_self,Function.update_self]
  rw [Function.update_of_ne hi,Function.update_of_ne ((r.index k).injective.ne hi),word_apply]

theorem overwrite_table (x : Site → Y) (z : Word Y k) :
    overwrite (box k) (r.table x) (r.word k z) = r.table (overwrite (box k) x z) := by
  funext i
  obtain ⟨i,rfl⟩ := r.site.surjective i
  rw [table_site]
  by_cases hi : i ∈ box k
  · let d : ↥(box k) := ⟨i,hi⟩
    change overwrite (box k) _ _ (r.index k d).val =
      r.letter (overwrite (box k) x z d.val)
    rw [overwrite_val,overwrite_val,word_apply]
  simp only [overwrite,box_iff,hi,dite_false,table_site]

theorem evaluation_table (i : Site) (x : Site → Y) (c : Y) :
    evaluation (r.site i) (r.table x) (r.letter c) =
      Function.update (r.table (fun j => x (j+i))) 0 (r.letter c) := by
  unfold evaluation
  refine congrArg (fun y : Site → Y => Function.update y 0 (r.letter c)) (funext fun t => ?_)
  obtain ⟨j,rfl⟩ := r.site.surjective t
  rw [←additive,table_site,table_site]

variable [Fintype Y] {w : Weight} {v : Space Y} {r}

theorem Symmetric.evaluation (h : r.Symmetric w v) (i : Site) (x : Site → Y) (b c : Y) :
    read w (evaluation (r.site i) (r.table x) (r.letter b)) v -
      read w (evaluation (r.site i) (r.table x) (r.letter c)) v =
    read w (evaluation i x b) v - read w (evaluation i x c) v := by
  rw [evaluation_table,evaluation_table]
  exact h (fun j => x (j+i)) b c

end UniqueCFT.Report.Null.Relabel
end
