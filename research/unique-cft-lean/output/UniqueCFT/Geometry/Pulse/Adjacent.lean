module

public import UniqueCFT.Geometry.Pulse.Separate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Adjacent open arms commute by separating their points at the
common end cap. In that cap's rest frame the preceding arm is on
the inward side of its rim. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set

variable {R L : ℝ} {right : Bool} {p y : Point} {b c : ℝ → ℝ}

theorem move_right_inv (a b c : ℝ) (p : Point) :
    move a b c (move (-a) (-b) (2*b*a-c) p) = p := by
  rw [move_comp, add_neg_cancel, add_neg_cancel, show c+(2*b*a-c)+2*b*(-a) = 0 by ring,
    move_zero]

theorem spacelike_symm (h : spacelike p y) : spacelike y p := by
  unfold spacelike at *
  rwa [show (y.1 - p.1) * (y.2.2 - p.2.2) + (y.2.1 - p.2.1)^2 =
    (p.1 - y.1) * (p.2.2 - y.2.2) + (p.2.1 - y.2.1)^2 by ring]

theorem spacelike_adjacent (hp : outside R right p) (hy : y ∈ arm R L right b c) :
    spacelike (move (orient right L) (orient right (b L)) (c L) p) y := by
  let a := orient right L
  let d := orient right (b L)
  let r := move (-a) (-d) (2*d*a - c L) y
  have he : move a d (c L) r = y := move_right_inv _ _ _ _
  have h : y ∈ rawArm R L right b c := interior_subset hy
  have hu : r.2.2 ∈ Icc (-R) R := abs_le.mp h.1.1.le
  have hx : orient right r.2.1 < width R r.2.2 := by
    have ht := h.2.1
    cases right <;> simp only [r, a, d, orient_false, orient_true, move] at ht ⊢ <;>
      linarith only [ht]
  have hs : ∀ u ∈ Icc (-R) R, spacelike r (rim R right u) := by
    intro u hu
    have hv := h.2.2 (u,1) (Or.inl ⟨hu,rfl⟩)
    simp only [one_mul, cap_eq_move] at hv
    apply (move_spacelike a d (c L) _ _).mp
    rw [he]
    exact hv
  exact he ▸ (move_spacelike a d (c L) _ _).mpr (hp.separate hu hx hs)

end UniqueCFT.Geometry.Pulse
end
