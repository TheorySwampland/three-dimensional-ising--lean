module

public import UniqueCFT.Geometry.Polygon.Cycle
public import UniqueCFT.Geometry.Polygon.Parameter

/-! Center the polygon so that changing the rounding radius at fixed
inradius affects only the circular arcs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Polygon

open Set Real Metric

def radialVertex (n : ℕ) (q r : ℝ) : ℂ :=
  Complex.mk ((q-r) * tan (turn n / 2)) (q-r)

def centered (n : ℕ) (q r : ℝ) : Set ℂ :=
  {z | z - radialVertex n q r ∈ rounded n (side n q r) r}

end UniqueCFT.Geometry.Polygon
end
