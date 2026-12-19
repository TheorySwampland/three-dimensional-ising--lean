module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! An integral limit for a uniformly converging family on a fixed finite
measure set. No measurability or bounds at earlier scales are needed. -/

@[expose] public section
namespace StressTensor.IsingIII.WardCharge

open Filter MeasureTheory
open scoped Topology

/-- A single integrable majorant suffices on the tail. Outside the common
support both the approximants and their limit vanish. -/
theorem tendsto_integral_of_uniform {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {l : Filter ι} [l.IsCountablyGenerated] {S : Set X}
    {F : ι → X → ℝ} {f : X → ℝ} (hS : MeasurableSet S) (hfin : μ S < ⊤)
    (hu : TendstoUniformlyOn F f l S)
    (hF : ∀ᶠ r in l, Integrable (F r) μ) (hf : Integrable f μ)
    (hz : ∀ x ∉ S, (∀ r, F r x = 0) ∧ f x = 0) :
    Tendsto (fun r => ∫ x, F r x ∂μ) l (𝓝 (∫ x, f x ∂μ)) := by
  let B := S.indicator (fun _ => (1 : ℝ))
  have hB : Integrable B μ :=
    (integrable_indicator_iff hS).mpr (integrableOn_const hfin.ne)
  refine tendsto_integral_filter_of_dominated_convergence (fun x => B x + ‖f x‖)
    (hF.mono fun _ h => h.aestronglyMeasurable) ?_ (hB.add hf.norm) ?_
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 one_pos] with r hr
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ S
    · rw [show B x = 1 from Set.indicator_of_mem hx _]
      have ht := dist_triangle (F r x) (f x) 0
      rw [dist_zero_right, dist_comm (F r x), dist_zero_right] at ht
      exact ht.trans (add_le_add_left (hr x hx).le _)
    · rw [(hz x hx).1 r, (hz x hx).2, show B x = 0 from Set.indicator_of_notMem hx _,
        norm_zero, add_zero]
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ S
    · exact hu.tendsto_at hx
    · simp only [(hz x hx).1, (hz x hx).2, tendsto_const_nhds]

end StressTensor.IsingIII.WardCharge
