module

public import UniqueCFT.Geometry.Sector.Tilt
import Mathlib.Tactic.Ring

/-! Null coordinates adapted to each spatial direction. The right
wedge at angle zero is the standard wedge in (q,x,v) coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Wedge RayCut
open scoped Real

def wedge (s b θ : ℝ) : Set Point :=
  {p | projection θ p < s ∧ b < projection (θ + π) p}

theorem projection_zero (p : Point) : projection 0 p = -p.1 := by
  simp only [projection,depth,Real.cos_zero,Real.sin_zero]
  ring

theorem projection_pi (p : Point) : projection π p = p.2.2 := by
  simp only [projection,depth,Real.cos_pi,Real.sin_pi]
  ring

theorem projection_add_pi (θ : ℝ) (p : Point) :
    projection (θ + π) p = p.2.2 - p.1 - projection θ p := by
  simp only [projection,depth,Real.cos_add_pi,Real.sin_add_pi]
  ring

theorem wedge_zero (s b : ℝ) :
    wedge s b 0 = {p | -s < p.1 ∧ b < p.2.2} := by
  ext p
  simp only [wedge,Set.mem_ofPred_eq,projection_zero,zero_add,projection_pi,neg_lt]

end UniqueCFT.Geometry.Sector
end
