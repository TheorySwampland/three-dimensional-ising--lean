module

public import UniqueCFT.Entropy.Inner.Radial.Variation
public import UniqueCFT.Lattice.Inner.Radial.Lower

/-! Signed variation and the finite-arm lower bound for the actual
critical plane. No angular or geometric comparison hypothesis remains. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open MeasureTheory Set Real QFTModel.Ising3D
open UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Sweep.Inner.Polygon

theorem radialFormula (ν : CriticalState) : RadialFormula ν := by
  intro n hn q hq
  have h := planeStripEntropy ν
  filter_upwards [radial_ae_differentiable h hn hq, ae_restrict_mem measurableSet_Iio] with t hd ht
  exact radial_signed_variation h hn ((lt_log_iff_exp_lt hq).mp ht) hd

theorem radialLower (ν : CriticalState) {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1) :
    RadialLower ν p 8 :=
  (radialFormula ν).lower hp

end UniqueCFT.Selection.FiniteArm
end
