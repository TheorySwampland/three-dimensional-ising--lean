module

public import UniqueCFT.Lattice.Report.Spatial.LayerPull

/-! Relabeling pulls back the translated insertion. The site sum
is reindexed by the exact permutation, while the common reference
term cancels on each translated copy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Relabel

open QFTModel.Ising3D Projection
open Radial (Weight read)
open scoped Classical

variable {Y : Type} (r : Relabel Y) {ρ C : ℝ} {f : (Site → Y) → ℝ}

theorem table_shift (i : Site) (x : Site → Y) :
    r.table (shift i x) = shift (r.site i) (r.table x) := by
  funext j
  obtain ⟨k,rfl⟩ := r.site.surjective j
  rw [table_site,shift,shift,← r.additive,table_site]

theorem table_decay (h : Decay ρ C f) : Decay ρ C (f ∘ r.table) :=
  ⟨h.pos,h.lt,h.nonneg,fun _ => h.bound _,fun m x y hxy => h.vary _ _ _ (r.table_box m x y hxy)⟩

theorem total_table (a : Y) (h : Decay ρ C f) (x : Site → Y) :
    total a f (r.table x) - total a f (r.table (Function.update x 0 a)) =
      total a (f ∘ r.table) x := by
  have he : Function.update (r.table (Function.update x 0 a)) 0 a =
      Function.update (r.table x) 0 a := by rw [← r.table_zero_change,Function.update_idem]
  unfold Projection.total
  rw [← (h.change_summable _ _).tsum_sub (h.change_summable _ _),
    ← r.site.tsum_eq]
  refine tsum_congr fun j => ?_
  simp only [change,he,sub_sub_sub_cancel_right,Function.comp_apply,table_shift]

variable [Fintype Y]

theorem pull_bracket (w : Weight) (a : Y) (h : Decay ρ C f) (hw : w.value^2*ρ < 1) :
    r.pull w a (bracket w a f) = bracket w a (f ∘ r.table) := by
  apply lp.ext
  funext n y
  rw [r.pull_apply,(r.table_decay h).bracket_apply hw]
  have hr (x) : read w x (bracket w a f) = Projection.total a f x := h.read_bracket hw a x
  simp only [hr,r.total_table a h]

end UniqueCFT.Report.Null.Relabel
end
