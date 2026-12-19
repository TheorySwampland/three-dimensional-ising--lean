module

public import StressTensor.IsingIII.WardCharge.Surface.Ball.Support
public import StressTensor.IsingIII.WardCharge.Surface.Profile
import StressTensor.IsingIII.WardCharge.Surface.Normal
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The shrinking cutoff tends to the volume indicator almost everywhere.
This argument involves arbitrary scalar data and no correlation kernels. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Surface.Ball

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology ContDiff

variable {r : ℝ} {F : Point 2 → Point 2}

theorem divField_integrable (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    Integrable (divField F) volume := by
  refine (divField_continuous hF).integrable_of_hasCompactSupport (hc.mono' ?_)
  intro u hu
  by_contra hn
  have hz (i : Fin 3) : (fun z => F z i) =ᶠ[𝓝 u] fun _ => 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hn).mono fun _ h => congrFun h i
  apply hu
  simp [divField, fun i => (hz i).fderiv_eq (𝕜 := ℝ)]

/-- The radial cutoff approximates integration over the open ball.
The sphere is a null set for the ambient volume measure. -/
theorem volume_limit (o : Point 2) (hr : 0 < r) {f : Point 2 → ℝ} (hf : Integrable f volume) :
    Tendsto (fun ε => ∫ u, edge r ε (radius (u - o)) * f u) (𝓝[>] 0)
      (𝓝 (∫ u in interiorSet o r, f u)) := by
  rw [← integral_indicator (interior_open o r).measurableSet]
  have hρ : Continuous (fun u : Point 2 => radius (u - o)) :=
    radius_continuous.comp (continuous_id.sub continuous_const)
  have hn : ∀ᵐ u ∂volume, radius (u - o) ≠ r := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using sphere_null o hr
  refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖f u‖)
    (Eventually.of_forall fun ε =>
      ((edge_smooth r ε).continuous.comp hρ).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun ε => Eventually.of_forall fun u => ?_) hf.norm ?_
  · have h₀ : 0 ≤ edge r ε (radius (u - o)) := Real.smoothTransition.nonneg _
    have h₁ : edge r ε (radius (u - o)) ≤ 1 := Real.smoothTransition.le_one _
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg h₀]
    exact mul_le_of_le_one_left (norm_nonneg _) h₁
  filter_upwards [hn] with u hu
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine tendsto_const_nhds.congr' ?_
  rcases hu.lt_or_gt with h | h
  · filter_upwards [self_mem_nhdsWithin, ht.eventually_lt_const (sub_pos.mpr h)] with ε hε hlt
    rw [Set.indicator_of_mem (show u ∈ interiorSet o r from h),
      edge_left hε (by linarith only [hlt] : radius (u-o) ≤ r - ε), one_mul]
  · filter_upwards [self_mem_nhdsWithin, ht.eventually_lt_const (sub_pos.mpr h)] with ε hε hlt
    rw [Set.indicator_of_notMem (show u ∉ interiorSet o r from h.not_gt),
      edge_right hε (by linarith only [hlt] : r + ε ≤ radius (u-o)), zero_mul]

end StressTensor.IsingIII.WardCharge.Surface.Ball
end
