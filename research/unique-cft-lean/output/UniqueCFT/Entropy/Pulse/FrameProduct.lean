module

public import UniqueCFT.Entropy.Pulse.FrameMotion
import Mathlib.Tactic.Ring

/-! The same Weyl implementation is multiplicative under concatenation.
In particular a local substitution with matching integer data changes
neither the terminal disk nor the vacuum unitary on the remaining path. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.RailMotion

open Geometry Geometry.Wedge Geometry.Pulse PulseWord

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : Wedge.System H) {R h τ k : ℝ}

theorem shift_mul (a b c d e f : ℝ) :
    shift S a b c * shift S d e f = shift S (a+d) (b+e) (c+f+2*b*d) := by
  unfold shift
  rw [mul_assoc, ← mul_assoc (S.weyl.op a b), (S.weyl.central a b _).eq,
    mul_assoc (S.weyl.vertical (f-d*e)), S.weyl.product, ← mul_assoc, ← mul_assoc,
    ← S.weyl.vertical.add, ← S.weyl.vertical.add]
  congr 2
  ring

variable (V : RailMotion S.net S.modular.vacuum R)

theorem op_append (h τ k : ℝ) (p q : Path) :
    (frames S V h τ k).op (p ++ q) = (frames S V h τ k).op p * (frames S V h τ k).op q := by
  simp only [frames, duration_append, endBend_append, endDrift_append,
    mul_assoc, mul_inv_cancel_left]
  rw [← mul_assoc (shift S _ _ _), shift_mul]
  congr 3 <;> ring

theorem op_eq {p q : Path} (he : Path.endpoint p = Path.endpoint q) :
    (frames S V h τ k).op p = (frames S V h τ k).op q := by
  simp only [frames, endBend, endDrift, duration, he]

theorem op_nil (h τ k : ℝ) : (frames S V h τ k).op [] = 1 := by
  have he := op_append S V h τ k [] []
  exact mul_left_cancel (he.symm.trans (mul_one _).symm)

end UniqueCFT.Entropy.Pulse.RailMotion
end
