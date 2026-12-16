module

public import UniqueCFT.Lattice.Report.Null.Resampling.Relabel
public import UniqueCFT.Lattice.Report.Arc.Posterior
public import UniqueCFT.Lattice.Report.Arc.OddPanel

/-! Transforming an individual report panel is the same operation
as relabeling the entire observed fine box, with its center moved
to the corresponding coarse site. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Null Radial Response.Block
open Null.Resampling (Word)
open scoped Classical TensorProduct

variable {A Y : Type} [CommRing A] [Algebra ℝ A] {n j : ℕ}

namespace Null.Relabel

variable (r : Relabel Y)

def cellIndex (ho : Odd n) : Equiv.Perm (Index n) where
  toFun i := ⟨r.site i.val,(r.cell_iff ho _).mpr i.property⟩
  invFun i := ⟨r.site.symm i.val,(r.cell_iff ho _).mp
    (by rw [Equiv.apply_symm_apply]; exact i.property)⟩
  left_inv _ := Subtype.ext (Equiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (Equiv.apply_symm_apply _ _)

def panelMap (ho : Odd n) : Equiv.Perm (Table n Y) :=
  Equiv.arrowCongr (r.cellIndex ho) r.letter

theorem panelMap_apply (ho : Odd n) (u : Table n Y) (s : Index n) :
    r.panelMap ho u (r.cellIndex ho s) = r.letter (u s) := by
  change r.letter (u ((r.cellIndex ho).symm (r.cellIndex ho s))) = _
  rw [Equiv.symm_apply_apply]

end Null.Relabel

namespace Arc

variable [Fintype Y] {B : Base A} {r : Relabel Y}

def Reading.Equivariant (T : Reading B n Y) (r : Relabel Y) (ho : Odd n) : Prop :=
  ∀ z b, T.value (r.panelMap ho z) (r.letter b) = T.value z b

namespace Posterior

omit [Fintype Y] in
theorem panel_relabel (r : Relabel Y) (ho : Odd n) (a : Y) (z : Word Y (size n j))
    {k : Site} (hk : k ∈ box j) :
    panel n j a (r.word (size n j) z) (r.site k) = r.panelMap ho (panel n j a z k) := by
  funext s
  obtain ⟨s,rfl⟩ := (r.cellIndex ho).surjective s
  rw [Relabel.panelMap_apply]
  let d : ↥(box (size n j)) := ⟨(Formula.offset n k s).val,cell_in
    (Formula.offset n k s).property hk⟩
  have he : (Formula.offset n (r.site k) (r.cellIndex ho s)).val = r.site d.val := by
    change r.site s.val + n • r.site k = r.site (s.val + n • k)
    rw [Relabel.additive,Relabel.site_nsmul]
  rw [panel,panel,he]
  change Update.fill _ _ _ (r.index (size n j) d).val =
    r.letter (Update.fill _ _ z d.val)
  simp only [Update.fill,dite_eq_left (r.index (size n j) d).property,dite_eq_left d.property]
  exact r.word_apply z d

theorem likelihood_relabel (a : Y) {T : Reading B n Y} {ho : Odd n}
    (h : T.Equivariant r ho) (x : Site → Y) (z : Word Y (size n j)) :
    likelihood a T j (r.table x) (r.word (size n j) z) = likelihood a T j x z := by
  symm
  refine Finset.prod_nbij' r.site r.site.symm (fun i hi => (r.box_iff j i).mpr hi)
    (fun i hi => r.box_symm _ _ hi) (fun i _ => r.site.symm_apply_apply i)
    (fun i _ => r.site.apply_symm_apply i) ?_
  intro k hk
  rw [panel_relabel r ho a z hk,Relabel.table_site,h]

end Posterior
end Arc
end UniqueCFT.Report
end
