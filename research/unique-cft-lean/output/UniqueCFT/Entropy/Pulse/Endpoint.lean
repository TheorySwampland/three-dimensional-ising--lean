module

public import UniqueCFT.Entropy.Pulse.Trajectory
public import UniqueCFT.Geometry.Pulse.Frame
import Mathlib.Tactic.Ring

/-! Convert the integer frame of a word into its actual spacetime
motion. Reversing a path and measuring distances toward the left
gives exactly the inverse of the forward motion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord

def endBend (h τ k : ℝ) (w : Path) : ℝ :=
  (Path.coords h (mean τ k * h) (Path.endpoint w)).2.1

def endDrift (h τ k : ℝ) (w : Path) : ℝ :=
  (Path.coords h (mean τ k * h) (Path.endpoint w)).2.2

def transport (h τ k : ℝ) (w : Path) : Point → Point :=
  move (duration h w) (endBend h τ k w) (endDrift h τ k w)

variable (h τ k : ℝ)

theorem endBend_append (w v : Path) :
    endBend h τ k (w ++ v) = endBend h τ k w + endBend h τ k v := by
  unfold endBend
  rw [Path.endpoint_append, Path.coords_join]

theorem endDrift_append (w v : Path) :
    endDrift h τ k (w ++ v) =
      endDrift h τ k w + endDrift h τ k v + 2 * endBend h τ k w * duration h v := by
  unfold endDrift
  rw [Path.endpoint_append, Path.coords_join]
  rfl

theorem transport_append (w v : Path) (p : Point) :
    transport h τ k (w ++ v) p = transport h τ k w (transport h τ k v p) := by
  rw [transport, transport, transport, move_comp, duration_append, endBend_append, endDrift_append]

theorem transport_eq_of_endpoint {w v : Path} (he : Path.endpoint w = Path.endpoint v) :
    transport h τ k w = transport h τ k v := by
  simp only [transport, duration, endBend, endDrift, he]

@[simp] theorem duration_singleton (i : Stroke) : duration h [i] = span h i := by
  rw [duration_cons, duration_nil, add_zero]

theorem endBend_singleton (i : Stroke) :
    endBend h τ k [i] = mean τ (strength k i) * h := by
  cases i with
  | flat => simp [endBend, Path.coords,Path.endpoint,Path.step,Path.join,Path.horizontal,
      strength, mean]
  | pulse i =>
    cases i <;> simp [endBend,Path.coords,Path.endpoint,Path.step,Path.join,Path.horizontal,
      sign,strength,mean]

theorem endDrift_singleton (i : Stroke) :
    endDrift h τ k [i] = endBend h τ k [i] * span h i := by
  cases i <;> simp [endDrift,endBend, Path.coords,Path.endpoint,Path.step,Path.join,Path.horizontal]
  ring

theorem duration_reverse (w : Path) : duration h w.reverse = duration h w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons, duration_append, duration_singleton, duration_cons, ih, add_comm]

theorem endBend_reverse (w : Path) : endBend h τ k w.reverse = endBend h τ k w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons, endBend_append, ih, add_comm, ← endBend_append]
    rfl

theorem endDrift_reverse (w : Path) : endDrift h τ k w.reverse =
    2 * endBend h τ k w * duration h w - endDrift h τ k w := by
  induction w with
  | nil => simp [endDrift, Path.coords,Path.endpoint, Path.horizontal]
  | cons i w ih =>
    rw [List.reverse_cons, endDrift_append, ih, endBend_reverse,
      show i::w = [i] ++ w from rfl, endBend_append, endDrift_append, duration_append,
      duration_singleton, endDrift_singleton]
    ring

theorem transport_inverse (w : Path) (p : Point) :
    move (-duration h w.reverse) (-endBend h τ k w.reverse) (endDrift h τ k w.reverse)
      (transport h τ k w p) = p := by
  rw [duration_reverse, endBend_reverse, endDrift_reverse, transport, move_inv]

theorem transport_spacelike (w : Path) (p y : Point) :
    spacelike (transport h τ k w p) (transport h τ k w y) ↔ spacelike p y :=
  move_spacelike _ _ _ _ _

end UniqueCFT.Entropy.Pulse
end
