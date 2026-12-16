module

public import Mathlib.Analysis.Normed.Module.Basic

/-! Four closed sectors of the transverse square in the maximum norm.
The first coordinate of the label picks the leading axis, the second
its sign. The other coordinate traverses the same interval in every
chart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

abbrev Sector := Bool × Bool

def Sector.point (i : Sector) (r u : ℝ) : ℝ × ℝ :=
  let d := if i.2 then -r else r
  if i.1 then (r*u,d) else (d,r*u)

def Sector.slice {E : Type*} (i : Sector) (v : E × (ℝ × ℝ) → ℝ)
    (x : (E × ℝ) × ℝ) := v (x.1.1,i.point x.1.2 x.2)

end UniqueCFT.Rigidity.Newton
end
