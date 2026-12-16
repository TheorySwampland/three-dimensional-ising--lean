module

public import UniqueCFT.Lattice.Loop.RetainedTransfer
public import UniqueCFT.Lattice.Inner.Saturation.Lift
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Saturation at a moving aperture and the pointwise strip reading give
the physical slope error at the same center. All strip errors use the
uniform critical-plane estimate before integration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Real Filter QFTModel.Ising3D Entropy.Sweep FiniteArm
open Entropy.Sweep.Inner.Saturation
open scoped Topology

variable {ν : CriticalState} {P : AngularProfile} {C δ A α y : ℝ} {t : ℕ → ℝ} {k : ℕ → ℕ}

theorem pairLog_L1 (hα : 0 < α)
    (hx : ∀ s, Tendsto (fun j => pairLog (planeEntropy ν) (t j + s)) atTop (𝓝 y)) :
    Tendsto (fun j => ∫ s, |pairLog (planeEntropy ν) (t j+s)-y| ∂timeMeasure α)
      atTop (𝓝 0) := by
  have := timeMeasure.probability hα
  obtain ⟨D,_,hd⟩ := planePairLog_bounds ν
  have hl : (∫ _ : ℝ, (0:ℝ) ∂timeMeasure α) = 0 := integral_zero _ _
  rw [← hl]
  apply tendsto_integral_of_dominated_convergence (fun _ => D + |y|)
  · intro j
    exact (((pair_integrable ν hα (t j)).sub (integrable_const y)).abs).aestronglyMeasurable
  · exact integrable_const _
  · intro j
    refine Eventually.of_forall fun s => ?_
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (add_le_add
      ((abs_of_nonneg (hd _).1).trans_le (hd _).2) le_rfl)
  · exact Eventually.of_forall fun s => by
      simpa only [sub_self,abs_zero] using ((hx s).sub_const y).abs

theorem RetainedLimit.of_saturated {q : ℝ → ℝ → ℝ}
    (hr : Reserve P.p C P.η) (hp : P.p ≤ 1/12)
    (hl : LateLower (fun ε u => retainedReading ν P.α P.p C ε u - pairReading ν P.α u)
      P.η A δ) (hd : 0 < δ) (ht : Tendsto t atTop atTop) (hk : Tendsto k atTop atTop)
    (hs : Saturated (timeMeasure P.α)
      (fun j s => maskedArms ν (retainedWeight P.p C (P.scale (k j))) (t j+s)) q)
    (hx : ∀ s, Tendsto (fun j => pairLog (planeEntropy ν) (t j+s)) atTop (𝓝 (armSlope q))) :
    RetainedLimit ν P C t := by
  have := timeMeasure.probability P.kernel
  have hm := hs.slope.add (pairLog_L1 P.kernel hx)
  rw [add_zero] at hm
  refine of_moving hr hp hl hd ht hk (squeeze_zero (fun _ =>
    integral_nonneg fun _ => abs_nonneg _) ?_ hm)
  intro j
  let f := fun s => cutSlope ν (retainedMask P.p C (P.scale (k j))) (t j+s)
  let g := fun s => pairLog (planeEntropy ν) (t j+s)
  have hi : Integrable f (timeMeasure P.α) :=
    (timeMeasure.integrable_iff P.kernel _).mpr
      ((hr.retained (P.admissible (k j))).slope_weighted ν P.kernel _)
  have hj : Integrable g (timeMeasure P.α) := pair_integrable ν P.kernel _
  have hu := (hi.sub' (integrable_const (armSlope q))).abs
  have hv := (hj.sub' (integrable_const (armSlope q))).abs
  change (∫ s, |f s - g s| ∂timeMeasure P.α) ≤
    (∫ s, |f s - armSlope q| ∂timeMeasure P.α) + ∫ s, |g s - armSlope q| ∂timeMeasure P.α
  rw [← integral_add hu hv]
  apply integral_mono (hi.sub' hj).abs (hu.add hv)
  intro s
  exact (abs_sub_le (f s) (armSlope q) (g s)).trans_eq (by rw [abs_sub_comm _ (g s)]; rfl)

end UniqueCFT.Selection.Loop
end
