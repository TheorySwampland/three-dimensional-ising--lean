module

public import UniqueCFT.Entropy.Inner.Polygon.StripWing
public import UniqueCFT.Entropy.TubeExcess

/-! A fixed aspect ratio for the finite rectangle comparison. The
length unit s is one thousandth of the outer half-width. False indexes
the left or lower side and true the right or upper side. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle

def panel (s : ℝ) (i : Bool) : Set ℂ :=
  if i then strip (1000*s) (-(500*s)) (5000*s) else strip (1000*s) (-(5000*s)) (500*s)

def middle (s : ℝ) := strip (1000*s) (-(500*s)) (500*s)

def center (s : ℝ) (j : Bool) : ℂ := ⟨0,if j then 990*s else -(990*s)⟩

def lifted (s : ℝ) (j : Bool) (a b : ℝ) : Set ℂ :=
  {z | z - center s j ∈ tube (10*s) a b}

def disk (s : ℝ) (j : Bool) := lifted s j 0 0

def left (s : ℝ) (j : Bool) := lifted s j (-(1000*(10*s))) 0 \ disk s j

def right (s : ℝ) (j : Bool) := lifted s j 0 (1000*(10*s)) \ disk s j

def gap (S : Finset Site → ℝ) (s : ℝ) (ω : Circle × ℂ) :=
  cmi S (sites ω (panel s false \ middle s)) (sites ω (middle s))
    (sites ω (panel s true \ middle s))

def localCost (S : Finset Site → ℝ) (s : ℝ) (j : Bool) (ω : Circle × ℂ) :=
  cmi S (sites ω (left s j)) (sites ω (disk s j)) (sites ω (right s j))

end UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
end
