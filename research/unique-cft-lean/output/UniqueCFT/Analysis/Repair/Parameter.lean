module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Group.Arithmetic

/-! The physical radii as functions of the two auxiliary radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RepairRadius

def small (r : ℝ) := r / (1 + 2*r/3)

def outer (δ R r : ℝ) := R / (2*R/3 - 1 - 2*(R+r)/3*(1+r/3)*δ)

theorem measurable_small : Measurable small := by unfold small; fun_prop

theorem measurable_outer (δ : ℝ) : Measurable (Function.uncurry (outer δ)) := by
  unfold Function.uncurry outer
  fun_prop

end UniqueCFT.Geometry.RepairRadius
end
