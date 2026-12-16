module

public import UniqueCFT.Entropy.Loop.Fillet.Vertical
public import UniqueCFT.Entropy.Loop.ForceSupport
public import UniqueCFT.Entropy.Loop.ForceSample

/-! The rotated left shoulder in coordinates directed away from the
contact. The parameter t is its incoming inclination and β the angle
turned by the arc. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Turn

open Real Set

def joinX (s t β : ℝ) := s * (sin (t+β) - sin t)

def arc (s t x : ℝ) := s*cos t - √(s^2 - (x+s*sin t)^2)

def line (s t β x : ℝ) := (x*sin (t+β) - s*(1-cos β)) / cos (t+β)

def graph (s t β x : ℝ) := if x ≤ joinX s t β then arc s t x else line s t β x

def arm (s t β y : ℝ) := rotation (Circle.exp t) (point s β y)

def incline (t : ℝ) := 1/4 - 2*t

def endpoint : ℝ := (64*sin (1/4) - 3/4*(1-cos (1/4))) / cos (1/4)

def coeff (t : ℝ) :=
  (64*sin (t + incline t) - endpoint*cos (t + incline t)) / (1-cos (incline t))

def radius (R t : ℝ) := R * coeff t

def roof (R t : ℝ) := graph (radius R t) t (incline t)

def AtAngle (s t β : ℝ) : Prop := 0 < s ∧ 0 ≤ t ∧ 0 < β ∧ t+β ≤ 1/4

structure Range (R δ : ℝ) : Prop where
  positive : 0 < R
  width : 0 < δ
  small : δ ≤ 1/16
  scale : ∀ t ∈ Icc 0 δ, radius R t ∈ Icc (R/2) R
  direction : ∀ t ∈ Icc 0 δ, ∃ d : ℝ, HasDerivAt (radius R) d t ∧ d ≤ 0

end UniqueCFT.Entropy.Sweep.Shoulder.Turn
end
