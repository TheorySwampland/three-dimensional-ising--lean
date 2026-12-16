module

public import UniqueCFT.Entropy.Pulse.Variation.Window
import Mathlib.Tactic.Ring

/-! The ambient coordinate change and its effect on the profile edge.
Using an orientation on the lower rail allows both edges to be treated
as the same null graph after recentering. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Wedge PulseWord Set

variable {R h τ k t : ℝ} {l : Path} {i : Bool} {x c : ℝ}

def lensEquiv (R h τ k : ℝ) (l : Path) (i : Bool) (x c : ℝ) (ht : 0 < t) :
    Point ≃ₜ Point where
  toFun := lens R h τ k l i x c t
  invFun p := railFrame R (transport h τ k l (unzoom R i x c t p))
  left_inv p := by
    simp only [lens,unzoom_zoom i x c ht,transport,move_right_inv,railFrame_twice]
  right_inv p := by simp only [lens_place,zoom_unzoom i x c ht]
  continuous_toFun := by unfold lens zoom boost move; fun_prop
  continuous_invFun := by unfold unzoom transport move; fun_prop

theorem lens_spacelike (ht : 0 < t) (p q : Point) :
    spacelike (lens R h τ k l i x c t p) (lens R h τ k l i x c t q) ↔ spacelike p q := by
  rw [lens,lens,zoom_spacelike i x c ht,move_spacelike,spacelike_railFrame]

theorem open_lens (R h τ k : ℝ) (l : Path) (i : Bool) (x c : ℝ) (ht : 0 < t)
    {U : Set Point} (ho : IsOpen U) : IsOpen (lens R h τ k l i x c t '' U) :=
  (lensEquiv R h τ k l i x c ht).isOpenMap _ ho

/-- Put the chosen rail in upper orientation before applying the lens. -/
def frontal (R : ℝ) (i : Bool) : Point ≃ₜ Point where
  toFun p := if i then p else reflect (shiftRail (2*R) p)
  invFun p := if i then p else reflect (shiftRail (2*R) p)
  left_inv p := by cases i <;> simp [reflect,shiftRail]
  right_inv p := by cases i <;> simp [reflect,shiftRail]
  continuous_toFun := by
    cases i
    · exact continuous_reflect.comp (continuous_shiftRail _)
    · exact continuous_id
  continuous_invFun := by
    cases i
    · exact continuous_reflect.comp (continuous_shiftRail _)
    · exact continuous_id

theorem frontal_true (R : ℝ) (p : Point) : frontal R true p = p := rfl

theorem frontal_false (R : ℝ) (p : Point) :
    frontal R false p = reflect (shiftRail (2*R) p) := rfl

theorem frontal_twice (R : ℝ) (i : Bool) (p : Point) : frontal R i (frontal R i p) = p :=
  (frontal R i).symm_apply_apply p

theorem frontal_spacelike (R : ℝ) (i : Bool) (p q : Point) :
    spacelike (frontal R i p) (frontal R i q) ↔ spacelike p q := by
  cases i
  · rw [frontal_false,frontal_false,reflect_spacelike,shiftRail_spacelike]
  · rfl

theorem frontal_normal (R h τ k : ℝ) (l : Path) (i : Bool) (x c t : ℝ) (p : Point) :
    (lens R h τ k l i x c t (frontal R i p)).1 = p.1 / t := by
  cases i <;> simp [frontal_true,frontal_false,lens,zoom,boost,move,railFrame,reflect,shiftRail]
  ring

theorem frontal_edge (R h τ k : ℝ) (l : Path) (i : Bool) (x c t : ℝ)
    (g : Profile) (y : ℝ) :
    let z := y + x + offset R h τ k l i
    lens R h τ k l i x c t (frontal R i (0,z,g z)) =
      (0,y,focus x c t (backdrop R h τ k l i g) y) := by
  cases i <;> simp only [frontal_true,frontal_false,lens,zoom,boost,move,railFrame,reflect,
    shiftRail,focus,backdrop,offset,shear,orient_true,orient_false,Prod.mk.injEq] <;>
    exact ⟨by ring,by ring,by ring⟩

end UniqueCFT.Entropy.Pulse.Variation
end
