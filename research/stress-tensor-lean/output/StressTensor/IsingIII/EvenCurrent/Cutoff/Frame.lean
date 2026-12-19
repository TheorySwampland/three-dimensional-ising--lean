module

public import StressTensor.Ward.Test
public import UniqueCFT.Conformal.ObservationBoundJacobian

/-! A chain rule for a test transported by a special conformal map.
The inverse transpose of the derivative is the orthogonal frame
multiplied by the denominator. -/

@[expose] public section
namespace StressTensor.IsingIII.EvenCurrent

open Filter QFTInfra.Foundation UniqueCFT UniqueCFT.Observation
open QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

theorem denom_continuous (b : Point 2) : Continuous (specialDenom b) := by
  unfold specialDenom sqLength dotProduct
  fun_prop

/-- The component formula requires only the value identity on the regular domain. -/
theorem pull_partial {χ ψ : RealTest} {b : Point 2}
    (h : ∀ x, 0 < specialDenom b x → ψ (specialMap b x) = χ x)
    (x : Point 2) (hx : 0 < specialDenom b x) (k : Fin 3) :
    partialTest k ψ (specialMap b x) =
      specialDenom b x * ∑ i, localFrame b x k i * partialTest i χ x := by
  let v : Point 2 := ∑ i, localFrame b x k i • (Pi.single i 1 : Point 2)
  have hv : v = (localFrame b x).transpose.mulVec (Pi.single k 1) := by
    rw [Matrix.mulVec_single_one]
    funext i
    simp [v, Finset.sum_apply, Pi.single_apply, Matrix.col]
  have hd : specialDifferential b x v = (specialDenom b x)⁻¹ • (Pi.single k 1 : Point 2) := by
    change (specialDenom b x)⁻¹ • (localFrame b x).mulVec v = _
    rw [hv, Matrix.mulVec_mulVec, mul_eq_one_comm.mp (localFrame_orthogonal hx),
      Matrix.one_mulVec]
  have he : (⇑ψ ∘ specialMap b) =ᶠ[𝓝 x] ⇑χ := by
    filter_upwards [((denom_continuous b).tendsto x).eventually (lt_mem_nhds hx)] with y hy
    exact h y hy
  have hg := ((ψ.hasFDerivAt _).comp x (hasFDerivAt_specialMap hx)).congr_of_eventuallyEq he.symm
  have hu : fderiv ℝ χ x v = ∑ i, localFrame b x k i * partialTest i χ x := by
    simp only [v, map_sum, map_smul, smul_eq_mul, Ward.partial_apply]
  rw [← hu, Ward.partial_apply, hg.fderiv, ContinuousLinearMap.comp_apply, hd,
    map_smul, smul_eq_mul, mul_inv_cancel_left₀ hx.ne']

end StressTensor.IsingIII.EvenCurrent
