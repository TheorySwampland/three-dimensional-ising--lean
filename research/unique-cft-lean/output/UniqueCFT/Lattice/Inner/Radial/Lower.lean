module

public import UniqueCFT.Lattice.Inner.Radial.Estimate
public import UniqueCFT.Lattice.Inner.Symmetry
public import UniqueCFT.Entropy.Inner.Radial.Symmetry

/-! The finite-arm lower estimate on the orientation-averaged
critical lattice, with exact leading coefficient. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open MeasureTheory Set Real QFTModel.Ising3D
open UniqueCFT.Geometry.Polygon
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Inner.Polygon

theorem radialDrop_reflect (ν : CriticalState) (n : ℕ) (q t θ : ℝ) :
    radialDrop ν n q t (turn n - θ) = radialDrop ν n q t θ := by
  unfold radialDrop
  rw [rootCost_arc_reflect (planeEntropy_horizontalFlip ν)]

theorem RadialFormula.lower {ν : CriticalState} {p : ℝ} (h : RadialFormula ν)
    (hp : p ∈ Ioc (0 : ℝ) 1) : RadialLower ν p 8 := by
  intro n hn q hq
  filter_upwards [h n hn q hq, ae_restrict_mem measurableSet_Iio] with t hd ht
  have hu : exp t < q := (Real.lt_log_iff_exp_lt hq).mp ht
  rw [hd]
  exact radial_derivative_lower ν hn hp hu (radialDrop_reflect ν n q t)

end UniqueCFT.Selection.FiniteArm
end
