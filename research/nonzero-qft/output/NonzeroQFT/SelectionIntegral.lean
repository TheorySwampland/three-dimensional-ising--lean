module

public import ConstructiveQFT.OsterwalderSchraderAxiom.ScalarField
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Strict positivity of a smeared covariance integrand. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory

/-- A nonnegative integrable function has positive integral if it is continuous and positive
at one point. -/
theorem integral_pos_of_nonneg_of_continuousAt
    {h : Point 2 × Point 2 → ℝ} {c : Point 2 × Point 2}
    (hnonneg : ∀ z, 0 ≤ h z) (hintegrable : Integrable h volume)
    (hcontinuous : ContinuousAt h c) (hpositive : 0 < h c) :
    0 < ∫ z, h z := by
  apply (integral_pos_iff_support_of_nonneg hnonneg hintegrable).2
  apply Measure.measure_pos_of_mem_nhds volume
  exact (continuousAt_const.eventually_lt hcontinuous hpositive).mono fun _ hz => ne_of_gt hz

end ConstructiveQFT.Model.Ising3D.ScalingLimit
