module

public import UniqueCFT.Lattice.Report.Null.Resampling.RegularEnergy

/-! A bracket reads the sum of all translated density changes
under a single-site replacement, wherever that site is located. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Radial Instrument
open Projection (shift change bracket Decay)
open Allowed (evaluation)
open scoped Classical

variable {Y : Type} {r C : ℝ} {w : Weight} {f : (Site → Y) → ℝ}

private theorem evaluation_update (x : Site → Y) (d : Site) (c : Y) :
    evaluation d x c = shift d (Function.update x d c) := by
  funext t
  by_cases ht : t = 0
  · subst t
    simp [shift,evaluation]
  simp [evaluation,shift,ht,add_comm t d]

private theorem shift_twice (x : Site → Y) (i j : Site) :
    shift i (shift j x) = shift (i+j) x := by
  funext t
  simp only [shift,add_assoc,add_comm i j]

variable [Fintype Y]

theorem bracket_update (hf : Decay r C f) (hw : w.value^2*r < 1) (a : Y)
    (x : Site → Y) (d : Site) (c : Y) :
    HasSum (fun i : Site => f (shift i (Function.update x d c)) - f (shift i x))
      (read w (evaluation d x c) (bracket w a f) -
        read w (evaluation d x (x d)) (bracket w a f)) := by
  rw [hf.read_bracket hw,hf.read_bracket hw]
  apply (Equiv.addRight d).hasSum_iff.mp
  refine ((hf.change_summable a _).hasSum.sub (hf.change_summable a _).hasSum).congr_fun
    fun i => ?_
  have he : Function.update (evaluation d x c) 0 a =
      Function.update (evaluation d x (x d)) 0 a := by simp [evaluation]
  simp only [change,he,sub_sub_sub_cancel_right,Function.comp_apply,Equiv.coe_addRight]
  rw [evaluation_update,evaluation_update,Function.update_eq_self,shift_twice,shift_twice]

theorem bracket_increment (hf : Decay r C f) (hw : w.value^2*r < 1) (a : Y)
    (x : Site → Y) {S : Finset Site} (z b : ↥S → Y) (d : ↥S) :
    let v := before z b (rank S d.val)
    HasSum (fun i : Site => f (shift i (overwrite S x (Function.update v d (z d)))) -
      f (shift i (overwrite S x v))) (increment w x z b d (bracket w a f)) := by
  intro v
  have hd : v d = b d := ite_eq_right (lt_irrefl _)
  have ht := bracket_update hf hw a (overwrite S x v) d.val (z d)
  rw [overwrite_val,hd,←overwrite_update] at ht
  exact ht

end UniqueCFT.Report.Null.Resampling
end
