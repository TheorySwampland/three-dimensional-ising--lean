module

public import StressTensor.IsingIII.WardCharge.Surface.Region
import StressTensor.Ward.Test
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Integration by parts against a compact scalar cutoff on coordinate space. -/

@[expose] public section
namespace StressTensor.IsingIII.WardCharge.Surface.Ball

open MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

/-- Only the cutoff needs compact support. The vector field and its
derivatives are integrated after multiplication by compact tests. -/
theorem compact_parts {F : Point 2 → Point 2} (hF : ContDiff ℝ 1 F)
    {χ : RealTest} (hc : HasCompactSupport (χ : Point 2 → ℝ)) :
    Integrable (fun u => F u ⬝ᵥ (fun i => partialTest i χ u)) volume ∧
      (∫ u, χ u * divField F u) = -(∫ u, F u ⬝ᵥ (fun i => partialTest i χ u)) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Point 2)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 3 => (volume : Measure ℝ))
  have hi (i : Fin 3) : Integrable (fun u => F u i * partialTest i χ u) volume :=
    ((contDiff_pi.mp hF i).continuous.mul (partialTest i χ).continuous).integrable_of_hasCompactSupport
      (Ward.partial_compact i hc).mul_left
  have hj (i : Fin 3) :
      Integrable (fun u => χ u * fderiv ℝ (fun z => F z i) u (Pi.single i 1)) volume :=
    (χ.continuous.mul (((contDiff_pi.mp hF i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hc.mul_right
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  simp only [divField, dotProduct, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hj i), integral_finsetSum _ (fun i _ => hi i),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : Integrable (fun u => fderiv ℝ χ u (Pi.single i 1) * F u i) volume := by
    simpa only [Ward.partial_apply, mul_comm] using hi i
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hd (hj i)
    ((χ.continuous.mul (contDiff_pi.mp hF i).continuous).integrable_of_hasCompactSupport
      hc.mul_right)
    (fun u _ => χ.differentiable u) (fun u _ => (contDiff_pi.mp hF i).differentiable one_ne_zero u)
  simpa only [Ward.partial_apply, mul_comm] using h

end StressTensor.IsingIII.WardCharge.Surface.Ball
