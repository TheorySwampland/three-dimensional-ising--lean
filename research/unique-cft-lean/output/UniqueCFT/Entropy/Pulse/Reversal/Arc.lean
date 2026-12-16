module

public import UniqueCFT.Entropy.Pulse.Reversal.Path
public import UniqueCFT.Entropy.Pulse.Adjacent
public import UniqueCFT.Geometry.Pulse.Plane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Work in outward coordinates on either arm. The second piece of
a concatenated arc is the first frame's exact image of the second arc,
with the order reversed when reading the original left arm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord Set

variable {R h τ k : ℝ}

variable {a u : ℝ} {side : Bool} {w v : Path}

def outward (R h τ k : ℝ) (side : Bool) (w : Path) : Set Point :=
  arm R (duration h w) side (pathBend h τ k w) (pathDrift h τ k w)

def sweepPoint (R h τ k : ℝ) (side : Bool) (w : Path) (a u : ℝ) :=
  Geometry.Pulse.cap R side a (pathBend h τ k w a) (pathDrift h τ k w a) u

def pathFrame (h τ k : ℝ) (side : Bool) (w : Path) : Point ≃ₜ Point :=
  let a := orient side (duration h w)
  let b := orient side (endBend h τ k w)
  let c := endDrift h τ k w
  { toFun := move a b c
    invFun := move (-a) (-b) (2*b*a-c)
    left_inv := move_inv a b c
    right_inv := move_right_inv a b c
    continuous_toFun := by unfold move; fun_prop
    continuous_invFun := by unfold move; fun_prop }

theorem pathFrame_apply (p : Point) :
    pathFrame h τ k side w p = move (orient side (duration h w))
      (orient side (endBend h τ k w)) (endDrift h τ k w) p := rfl

theorem pathFrame_plane (z t : ℂ) (hn : z ≠ t) :
    spacelike (pathFrame h τ k side w (plane z)) (pathFrame h τ k side w (plane t)) :=
  (move_spacelike _ _ _ _ _).mpr ((spacelike_plane z t).mpr hn)

theorem pathFrame_right (h τ k : ℝ) (w : Path) :
    ⇑(pathFrame h τ k true w) = transport h τ k w := rfl

theorem pathFrame_left (h τ k : ℝ) (w : Path) :
    pathFrame h τ k false w.reverse = (pathFrame h τ k true w).symm := by
  ext1 p
  rw [pathFrame_apply, duration_reverse, endBend_reverse, endDrift_reverse]
  rfl

theorem outward_open (R h τ k : ℝ) (side : Bool) (w : Path) :
    IsOpen (outward R h τ k side w) := isOpen_interior

theorem Speed.sweep_start (s : Speed R h τ k) (side : Bool) (w : Path) (u : ℝ) :
    sweepPoint R h τ k side w 0 u = rim R side u := by
  obtain ⟨hb,hc⟩ := before k w s.step s.shoulder s.short (mul_pos s.shoulder s.step).le
  simp [sweepPoint,hb,hc,Geometry.Pulse.cap,rim]

theorem Speed.sweep_finish (s : Speed R h τ k) (side : Bool) (w : Path) (u : ℝ) :
    sweepPoint R h τ k side w (duration h w) u = pathFrame h τ k side w (rim R side u) := by
  obtain ⟨hb,hc⟩ := trajectory_end k w s.step s.shoulder s.short
  rw [sweepPoint,hb,hc,cap_eq_move]
  rfl

theorem Speed.sweep_prefix (s : Speed R h τ k) (side : Bool) (w v : Path)
    (ha : a ≤ duration h w) (u : ℝ) :
    sweepPoint R h τ k side (w++v) a u = sweepPoint R h τ k side w a u := by
  obtain ⟨hb,hc⟩ := before k v s.step s.shoulder s.short
    ((sub_nonpos.mpr ha).trans (mul_pos s.shoulder s.step).le)
  rw [sweepPoint,pathBend_append,pathDrift_append,hb,hc,add_zero,add_zero]
  rfl

theorem Speed.sweep_suffix (s : Speed R h τ k) (side : Bool) (w v : Path)
    (ha : 0 ≤ a) (u : ℝ) :
    sweepPoint R h τ k side (w++v) (duration h w+a) u =
      pathFrame h τ k side w (sweepPoint R h τ k side v a u) := by
  have hh : duration h w - τ*h ≤ duration h w+a :=
    (sub_le_self _ (mul_pos s.shoulder s.step).le).trans (le_add_of_nonneg_right ha)
  obtain ⟨hb,hc⟩ := after k w s.step s.shoulder s.short hh
  rw [sweepPoint, pathBend_append, pathDrift_append, hb,hc, add_sub_cancel_left,
    sweepPoint, pathFrame_apply, cap_eq_move, cap_eq_move, move_comp]
  cases side <;> simp only [orient_false, orient_true] <;> congr 1 <;> ring

end UniqueCFT.Entropy.Pulse
end
