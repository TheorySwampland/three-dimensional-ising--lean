module

public import UniqueCFT.Lattice.Report.Arc.ExpRing
public import UniqueCFT.Lattice.Report.Arc.SingleChange
public import UniqueCFT.Lattice.Report.Arc.RelabelReverse

/-! The output log ratio inherits each equivariance of the input
energy and of the report. The reference letter is allowed to move. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Output

open QFTModel.Ising3D Null Radial Posterior
open scoped Classical TensorProduct

variable {Y A : Type} [CommRing A] [Algebra ℝ A] {b : Null.Base A} {n : ℕ}
    {r : Relabel Y} {ho : Odd n}

theorem table_zero (r : Relabel Y) (x : Site → Y) : r.table x 0 = r.letter (x 0) :=
  by simpa only [r.site_zero] using r.table_site x 0

theorem table_update (r : Relabel Y) (x : Site → Y) (c : Y) :
    r.table (Function.update x 0 c) = Function.update (r.table x) 0 (r.letter c) := by
  funext i
  obtain ⟨j,rfl⟩ := r.site.surjective i
  rw [r.table_site]
  by_cases hj : j = 0
  · rw [hj,r.site_zero,Function.update_self,Function.update_self]
  have hi : r.site j ≠ 0 := by rw [←r.site_zero]; exact r.site.injective.ne hj
  rw [Function.update_of_ne hj,Function.update_of_ne hi,r.table_site]

theorem observed_zero (r : Relabel Y) (ho : Odd n) (x : Site → Y) :
    observed (n := n) 0 (r.table x) = r.panelMap ho (observed 0 x) := by
  funext i
  obtain ⟨j,rfl⟩ := (r.cellIndex ho).surjective i
  rw [r.panelMap_apply]
  change r.table x (r.site j.val+n • (0:Site)) = r.letter (x (j.val+n • (0:Site)))
  rw [smul_zero,add_zero,add_zero,r.table_site]

variable [Fintype Y] [FiniteDimensional ℝ A] {w : Weight} {a : Y}
    {q u : A ⊗[ℝ] Space Y} {T : Reading b n Y} {F : (Site → Y) → A}

def Origin (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading b n Y)
    (F : (Site → Y) → A) : Prop :=
  ∀ x c, expRing b (F (Function.update x 0 c) - F x) =
    eval x (reverse w a q T (single T 0 (x 0) c))

def Coordinates (w : Weight) (u : A ⊗[ℝ] Space Y) (F : (Site → Y) → A) : Prop :=
  ∀ (l : A →ₗ[ℝ] ℝ) (x : Site → Y), read w x (coefficient l u) = l (F x)

theorem single_relabel (ht : T.Equivariant r ho) (c d : Y) :
    r.reading.baseChange A (single T 0 (r.letter c) (r.letter d)) = single T 0 c d := by
  refine eval_ext fun x => ?_
  rw [Relabel.reading_eval,eval_single,eval_single,odds,odds,observed_zero r ho,ht,ht]

theorem Origin.relabel (h : Origin w a q T F) (hs : Solved w a q T)
    (he : Resampling.RegularEnergy w a q) (hq : r.SymmetricRing w q)
    (ht : T.Equivariant r ho) (x : Site → Y) (c : Y) :
    F (r.table (Function.update x 0 c)) - F (r.table x) = F (Function.update x 0 c) - F x := by
  apply expRing_injective b
  rw [table_update,h,h,table_zero,←r.reading_eval,hs.relabel he hq ht,single_relabel ht]

theorem Origin.symmetric (h : Origin w a q T F) (hs : Solved w a q T)
    (he : Resampling.RegularEnergy w a q) (hq : r.SymmetricRing w q)
    (ht : T.Equivariant r ho) (hu : Coordinates w u F) : r.SymmetricRing w u := by
  intro l x c d
  have hh := congrArg₂ (· - ·) (h.relabel hs he hq ht x c) (h.relabel hs he hq ht x d)
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,table_update,table_update] at hh
  rw [hu,hu,hu,hu,←map_sub,←map_sub,hh]

end UniqueCFT.Report.Arc.Output
end
