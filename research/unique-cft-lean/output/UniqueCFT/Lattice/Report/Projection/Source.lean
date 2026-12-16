module

public import UniqueCFT.Lattice.Report.Projection.Decompose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A bounded additive response invariant under translations and
annihilating constants is unchanged by passage to the ordered source. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection.Measurement

open QFTModel.Ising3D Filter
open Radial (Weight source)

variable {A : Type} [Fintype A] {w : Weight} {C r M : ℝ}
    {f : (Site → A) → ℝ} {L : ((Site → A) → ℝ) → ℝ}

theorem source_eq (h : Measurement w L M) (a : A) (hf : Decay r C f) (hw : w.value^2*r < 1) :
    L (source w a (bracket w a f) 0) = L f := by
  let b := f (fun _ => a)
  let e : (Site → A) → ℝ := fun _ => b
  have he : BoxBound w |b| e := BoxBound.constant w _
  have ht : w.value*r < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith only [w.lo]) hf.pos.le) hw
  have hr := hf.pos
  have hp := w.pos
  have hs := (summable_sites (by positivity) ht).mul_left (4*C)
  have hm := (summable_sites (by positivity) hw).mul_left (8*C)
  have hv (x) : HasSum (fun j => orderedChange a f j x) ((f-e) x) := hf.orderedChanges a x
  have hz := BoxBound.series (hf.orderedChange_box hw a) hs.hasSum hv
  have hu := h.series (hf.orderedChange_box hw a) hs hv
  have hd := h.series (hf.moved_box hw a) hm (hf.source_pieces hw a)
  have hq : (fun j => L (orderedChange a f j ∘ shift (-j))) = (fun j => L (orderedChange a f j)) :=
    funext fun j => h.translate (hf.orderedChange_box hw a j) (-j)
  rw [hq] at hd
  have hx := h.add hz he
  rw [sub_add_cancel,show L e = 0 from h.zero _,add_zero] at hx
  exact (hd.unique hu).trans hx.symm

end UniqueCFT.Report.Projection.Measurement
end
