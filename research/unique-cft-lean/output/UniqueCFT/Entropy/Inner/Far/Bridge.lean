module

public import UniqueCFT.Entropy.Inner.Far.Top
public import UniqueCFT.Entropy.Loop.Column.Proximity

/-! Four tangent disks on two vertical cuts. Index i selects the cut,
and j selects the upper or lower endpoint. The interior depth v is
positive on the column side of the corresponding horizontal tangent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column

open Set Metric

variable (g : Column)

def floorCurve (x : ℝ) :=
  min (g.N/100) ((min |x - g.anchor false| |x - g.anchor true|)^2 / (4*g.N))

def level (r : ℝ) (i j : Bool) :=
  if j then g.height r i + 3*g.ρ else -r/3

def tip (r : ℝ) (i j : Bool) : ℂ := ⟨-(g.anchor i),g.level r i j⟩

def rad (j : Bool) := if j then g.ρ else g.N/1000

def u (i : Bool) (z : ℂ) := |(-z.re) - g.anchor i|

def v (r : ℝ) (i j : Bool) (z : ℂ) :=
  if j then g.level r i j - z.im else z.im - g.level r i j

def slot (r : ℝ) (i : Bool) : Set ℂ :=
  {z | g.u i z ≤ min (g.v r i true z) (g.v r i false z) ∧
       3*g.rad true/2 ≤ g.v r i true z ∧ 3*g.rad false/2 ≤ g.v r i false z}

def center (r : ℝ) (i j : Bool) : ℂ :=
  ⟨-(g.anchor i),g.level r i j + (if j then -g.rad j else g.rad j)⟩

def disk (r : ℝ) (i j : Bool) := ball (g.center r i j) (g.rad j)

def J (r : ℝ) :=
  (g.disk r false true ∪ g.disk r false false) ∪ (g.disk r true true ∪ g.disk r true false)

def Hole (r : ℝ) := (g.slot r false ∪ g.slot r true) \ g.J r

end UniqueCFT.Entropy.Sweep.Inner.Far.Column
end
