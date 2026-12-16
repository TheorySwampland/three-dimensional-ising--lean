module

public import UniqueCFT.Geometry.Pulse.RailSwap

/-! A coordinate test for a platform of uniform cost at a point of one
rail. The second coordinate is physical width and the third is height.
The shear is measured before changing either unit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

variable {a L : ℝ}

/-- The small-normal-coordinate tail estimate and the transverse
Taylor bound must hold in the same moving frame. -/
structure FrameBound (i : Rails a L) (C ρ s x B : ℝ) : Prop where
  tangent : ∀ y, |i.g y - i.g x - 2*B*(y-x)| ≤
    C*s*(|y-x|/ρ + ((y-x)/ρ)^2)
  tail : ∀ z ∈ tailWindow a L, z.im ≤ ρ^2/(C*s) →
    ρ/C ≤ |z.re-x+B*z.im| ∧
    z.im - i.g x - 2*B*(z.re-x) - B^2*z.im ≤ C*s*(1+((z.re-x+B*z.im)/ρ)^2)

/-- Local clearance from the opposite rail and the two end caps.
Apply this to the swapped rails for a change at the lower edge. -/
structure Room (i : Rails a L) (C ρ s x : ℝ) : Prop where
  constant : 1 ≤ C
  width : 0 < ρ
  height : 0 < s
  normal : ρ^2 ≤ a*s
  frame : ∃ B, FrameBound i C ρ s x B
  gap : ∀ y, |y-x| ≤ ρ/C → ∀ u, s/C ≤ i.k u - i.g y + (y-u)^2/a
  cap : ∀ y, |y-x| ≤ ρ/C → ∀ z ∈ tailWindow a L,
    s/C ≤ z.im - i.g y + (y-z.re)^2/z.im

end UniqueCFT.Geometry.Pulse.Short
end
