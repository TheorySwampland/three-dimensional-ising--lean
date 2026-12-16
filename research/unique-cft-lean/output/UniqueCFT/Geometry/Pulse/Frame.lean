module

public import UniqueCFT.Geometry.Wedge.Coordinate
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-! The moving frame of a circular disk. The null coordinates of the
wedge net are `(q,x,u) = (z - t,x,z + t)`. Thus the last component
is fixed and the first component is the negative of the other light
coordinate in the trajectory formula. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge

/-- Horizontal translation, null rotation and longitudinal drift. -/
def move (a b c : ℝ) (p : Point) : Point :=
  (p.1 - 2*b*p.2.1 - b^2*p.2.2 - c, p.2.1 + a + b*p.2.2, p.2.2)

theorem move_comp (a b c d e f : ℝ) (p : Point) :
    move a b c (move d e f p) = move (a+d) (b+e) (c+f+2*b*d) p := by
  simp only [move, Prod.mk.injEq]
  exact ⟨by ring, by ring, trivial⟩

theorem move_zero (p : Point) : move 0 0 0 p = p := by simp [move]

theorem move_inv (a b c : ℝ) (p : Point) :
    move (-a) (-b) (2*b*a-c) (move a b c p) = p := by
  rw [move_comp, neg_add_cancel, neg_add_cancel, show 2*b*a-c+c+2*(-b)*a = 0 by ring,
    move_zero]

theorem move_spacelike (a b c : ℝ) (p y : Point) :
    spacelike (move a b c p) (move a b c y) ↔ spacelike p y := by
  unfold spacelike move
  dsimp only
  ring_nf

theorem move_reflect (a b c : ℝ) (p : Point) :
    reflect (move a b c p) = move a (-b) (-c) (reflect p) := by
  simp only [move, reflect, Prod.mk.injEq]
  exact ⟨by ring, by ring, trivial⟩

@[simp] theorem reflect_twice (p : Point) : reflect (reflect p) = p := by simp [reflect]

theorem reflect_spacelike (p y : Point) :
    spacelike (reflect p) (reflect y) ↔ spacelike p y := by
  unfold spacelike reflect
  dsimp only
  ring_nf

@[fun_prop] theorem continuous_reflect : Continuous reflect := by
  unfold reflect
  fun_prop

/-- The right side is positive, and the left side is its horizontal reflection. -/
def orient (right : Bool) (x : ℝ) := if right then x else -x

@[simp] theorem orient_true (x : ℝ) : orient true x = x := rfl
@[simp] theorem orient_false (x : ℝ) : orient false x = -x := rfl

@[simp] theorem orient_twice (right : Bool) (x : ℝ) :
    orient right (orient right x) = x := by cases right <;> simp

@[fun_prop] theorem continuous_orient (right : Bool) : Continuous (orient right) := by
  cases right
  · exact continuous_id.neg
  · exact continuous_id

/-- Half-width of the disk on the given null slice. -/
def width (R u : ℝ) := Real.sqrt (R^2 - u^2)

@[simp] theorem width_neg (R u : ℝ) : width R (-u) = width R u := by
  simp [width]

@[fun_prop] theorem continuous_width (R : ℝ) : Continuous (width R) := by
  unfold width
  fun_prop

/-- The initial semicircle on one side of the disk. -/
def rim (R : ℝ) (right : Bool) (u : ℝ) : Point := (u, orient right (width R u), u)

/-- The semicircle after moving a distance `a` from the disk along
the chosen side. The bend and drift are given in outward coordinates. -/
def cap (R : ℝ) (right : Bool) (a b c u : ℝ) : Point :=
  (u - 2*b*width R u - b^2*u - c, orient right (width R u + a + b*u), u)

theorem cap_eq_move (R : ℝ) (right : Bool) (a b c u : ℝ) :
    cap R right a b c u = move (orient right a) (orient right b) c (rim R right u) := by
  cases right <;> simp only [cap, move, rim, orient_true, orient_false, Prod.mk.injEq]
  exact ⟨by ring, by ring, trivial⟩

theorem reflect_rim (R : ℝ) (right : Bool) (u : ℝ) :
    reflect (rim R right u) = rim R right (-u) := by simp [rim, reflect]

theorem reflect_cap (R : ℝ) (right : Bool) (a b c u : ℝ) :
    reflect (cap R right a b c u) = cap R right a (-b) (-c) (-u) := by
  simp only [cap, reflect, width_neg, Prod.mk.injEq]
  exact ⟨by ring, congrArg _ (by ring), trivial⟩

end UniqueCFT.Geometry.Pulse
end
