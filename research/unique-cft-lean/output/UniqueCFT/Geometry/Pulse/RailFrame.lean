module

public import UniqueCFT.Geometry.Pulse.Frame
public import UniqueCFT.Geometry.Pulse.Rails
import Mathlib.Tactic.Ring

/-! From the central disk frame to the coordinates in which the two
null planes are at zero and one diameter. In ordinary spacetime this
is a vertical reflection followed by a translation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set

def railFrame (R : ℝ) (p : Point) : Point := (R - p.2.2, p.2.1, R - p.1)

@[simp] theorem railFrame_twice (R : ℝ) (p : Point) : railFrame R (railFrame R p) = p := by
  simp [railFrame]

@[fun_prop] theorem continuous_railFrame (R : ℝ) : Continuous (railFrame R) := by
  unfold railFrame
  fun_prop

def railEquiv (R : ℝ) : Point ≃ₜ Point where
  toFun := railFrame R
  invFun := railFrame R
  left_inv := railFrame_twice R
  right_inv := railFrame_twice R
  continuous_toFun := continuous_railFrame R
  continuous_invFun := continuous_railFrame R

theorem isOpen_railFrame (R : ℝ) {U : Set Point} (hu : IsOpen U) :
    IsOpen (railFrame R '' U) :=
  (railEquiv R).isOpenMap _ hu

theorem spacelike_railFrame (R : ℝ) (p y : Point) :
    spacelike (railFrame R p) (railFrame R y) ↔ spacelike p y := by
  simp only [spacelike, railFrame]
  ring_nf

@[simp] theorem width_radius (R : ℝ) : width R R = 0 := by simp [width]

theorem railFrame_upper (R a b c : ℝ) :
    railFrame R (cap R true a b c R) = (0,a + R*b,c + R*b^2) := by
  simp only [railFrame, cap, width_radius, orient_true, Prod.mk.injEq, sub_self, true_and]
  constructor <;> ring

theorem railFrame_lower (R a b c : ℝ) :
    railFrame R (cap R true a b c (-R)) = (2*R,a - R*b,2*R+c-R*b^2) := by
  simp only [railFrame, cap, width_neg, width_radius, orient_true, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

end UniqueCFT.Geometry.Pulse
end
