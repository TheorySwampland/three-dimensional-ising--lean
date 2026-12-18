module

public import StressTensor.KernelScale.Projection

/-! Inner and outer cubic record spaces. Strong continuity rules out any
jump of the closed space of observables on either side of a positive radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.KernelScale

open Filter MeasureTheory QFTInfra.Foundation Submodule
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial (Ambient)
open scoped Topology

variable {μ : FieldLaw} {Δ R : ℝ} (hs : IsScaleCovariant μ Δ)

include hs

theorem continuousAt_ball (hR : 0 < R) (b : Ambient μ) :
    ContinuousAt (fun r => (space μ (Metric.ball 0 r)).starProjection b) R :=
  continuousAt_projection hs scales_ball hR b

theorem continuousAt_exterior (hR : 0 < R) (b : Ambient μ) :
    ContinuousAt (fun r => (space μ {x | r < ‖x‖}).starProjection b) R :=
  continuousAt_projection hs scales_exterior hR b

/-- Any vector local in every slightly larger cube is already local in
the open cube. -/
theorem mem_ball (hR : 0 < R) {b : Ambient μ}
    (hb : ∀ r, R < r → b ∈ space μ (Metric.ball 0 r)) :
    b ∈ space μ (Metric.ball 0 R) := by
  have ht := (continuousAt_ball hs hR b).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi R))
  apply starProjection_eq_self_iff.mp
  refine tendsto_nhds_unique ht ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (starProjection_eq_self_iff.mpr (hb r hr)).symm

/-- The exterior analogue uses smaller positive radii and permits
unbounded exterior records. -/
theorem mem_exterior (hR : 0 < R) {b : Ambient μ}
    (hb : ∀ r, 0 < r → r < R → b ∈ space μ {x | r < ‖x‖}) :
    b ∈ space μ {x | R < ‖x‖} := by
  have ht := (continuousAt_exterior hs hR b).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Iio R))
  apply starProjection_eq_self_iff.mp
  refine tendsto_nhds_unique ht ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hR)] with r hr hr'
  exact (starProjection_eq_self_iff.mpr (hb r hr' hr)).symm

/-- Stability of the inner projection with both radii and vectors moving. -/
theorem tendsto_ball {ι : Type*} {l : Filter ι} {r : ι → ℝ} {b : ι → Ambient μ}
    {x : Ambient μ} (hR : 0 < R) (hr : Tendsto r l (𝓝 R)) (hb : Tendsto b l (𝓝 x)) :
    Tendsto (fun i => (space μ (Metric.ball 0 (r i))).starProjection (b i))
      l (𝓝 ((space μ (Metric.ball 0 R)).starProjection x)) := by
  refine ((continuousAt_ball hs hR x).tendsto.comp hr).congr_dist ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
    (show Tendsto (fun i => dist x (b i)) l (𝓝 0) by simpa using (tendsto_const_nhds (x := x)).dist hb)
  simp only [Function.comp_apply, dist_eq_norm, ← map_sub]
  exact Submodule.norm_starProjection_apply_le _ _

/-- Stability of the outer projection with both radii and vectors moving. -/
theorem tendsto_exterior {ι : Type*} {l : Filter ι} {r : ι → ℝ} {b : ι → Ambient μ}
    {x : Ambient μ} (hR : 0 < R) (hr : Tendsto r l (𝓝 R)) (hb : Tendsto b l (𝓝 x)) :
    Tendsto (fun i => (space μ {p | r i < ‖p‖}).starProjection (b i))
      l (𝓝 ((space μ {p | R < ‖p‖}).starProjection x)) := by
  refine ((continuousAt_exterior hs hR x).tendsto.comp hr).congr_dist ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
    (show Tendsto (fun i => dist x (b i)) l (𝓝 0) by simpa using (tendsto_const_nhds (x := x)).dist hb)
  simp only [Function.comp_apply, dist_eq_norm, ← map_sub]
  exact Submodule.norm_starProjection_apply_le _ _

end StressTensor.KernelScale
end
