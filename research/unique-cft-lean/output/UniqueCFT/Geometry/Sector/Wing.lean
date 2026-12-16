module

public import UniqueCFT.Geometry.Sector.Pair
public import UniqueCFT.Geometry.Pulse.Arm
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! The finite-speed disk and wings, in the coordinates of the moving disk.
A spatial half-turn followed by time translation places the cone apex at zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Wing

open Wedge Pulse Set

def turn (R : ℝ) (p : Point) : Point := (-R-p.2.2,-p.2.1,R-p.1)

def sheet (R k : ℝ) (p : Point) : Prop :=
  (p.1 = p.2.2 ∧ |p.2.1| ≤ width R p.2.2) ∨
    (width R p.2.2 < |p.2.1| ∧
      p.1 = p.2.2 - k * (p.2.1^2 - (width R p.2.2)^2) / (1+k*p.2.2))

def patch (R k : ℝ) (F : Profile) : Set Point :=
  {p | sheet R k p ∧ |p.2.2| < R ∧ (R+p.2.2)*F (-p.2.1/(R+p.2.2)) < 2*R}

def wing (R k : ℝ) (F : Profile) (i : Bool) : Set Point :=
  patch R k F ∩ {p | width R p.2.2 < orient i p.2.1}

def turnEquiv (R : ℝ) : Point ≃ₜ Point where
  toFun := turn R
  invFun p := (R-p.2.2,-p.2.1,-R-p.1)
  left_inv p := by simp [turn]
  right_inv p := by simp [turn]
  continuous_toFun := by unfold turn; fun_prop
  continuous_invFun := by fun_prop

@[fun_prop] theorem continuous_turn (R : ℝ) : Continuous (turn R) :=
  (turnEquiv R).continuous

theorem turn_spacelike (R : ℝ) (p y : Point) :
    spacelike (turn R p) (turn R y) ↔ spacelike p y := by
  simp only [turn,spacelike]
  ring_nf

end UniqueCFT.Geometry.Sector.Wing
end
