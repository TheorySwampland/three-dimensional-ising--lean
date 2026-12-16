module

public import UniqueCFT.Conformal.ObservationBoundChartProfile
public import UniqueCFT.Lattice.Even.Moment

/-! All moment orders on a fixed regular window have the same limit
in the global and recentered coordinates. This transfers to the
logarithms of the noisy likelihoods at the actual masked observation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Tiling Sampling
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    (hg : G.ChartBounds) {K : CorrelationKernel}

/-- The convergence holds at every fixed tensor order, without requiring
a pointwise estimate on a coincidence hyperplane or a mask boundary. -/
theorem tendsto_tensorError (hK : RepresentsSeparatedMoments μ K)
    (hs : SimilarityCovariant Δ K) (c : G.CellIndex) (j : Fin 3) (k : ℕ) :
    Tendsto (fun n => hg.tensorError n c j k) atTop (𝓝 0) := by
  have ht : SampledMomentLimit ν p K G.sampler :=
    tendsto_sampled_moment (ν := ν) G.limit hK G.sampler
  have hD : IsCompact (G.chartWindow c) := isCompact_window _ _ _
  obtain ⟨B, hB⟩ := G.compactDose.bounded
  let b := timeParameter (signedStep s.h j)
  have hcenter : 0 < specialDenom b (G.centerAt c) :=
    G.regular.regular j (G.centerAt c)
      (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact G.centerAt_le c))
  have hloc : ∀ x ∈ G.chartWindow c,
      0 < centeredDenom (G.centerAt c) (G.chartParameter c j.castSucc.castSucc) x :=
    fun x hx => lt_of_lt_of_le (by norm_num) (hg.regular c _ hx).1
  have hfull : ∀ x ∈ G.chartWindow c, 0 < centeredDenom 0 b x := by
    intro x hx
    have hr := hloc x hx
    rw [G.chartParameter_global] at hr
    rw [centeredDenom, sub_zero, specialDenom_centered hcenter]
    exact mul_pos hcenter hr
  have hl := tendsto_sampledChartKernel ht G.limit hK hD hloc G.compactDose.measurable hB Δ k
  have hr := tendsto_sampledChartKernel ht G.limit hK hD hfull G.compactDose.measurable hB Δ k
  have he : G.chartMomentKernel K c j.castSucc.castSucc G.dose k
      =ᵐ[Measure.pi (fun _ : Fin k => volume.restrict (G.chartWindow c))]
      (fun x => (∏ i, G.dose (x i) * centeredDenom 0 b (x i) ^ (-Δ)) *
        K k (centeredMap 0 b ∘ x)) := by
    refine (hg.momentKernel_ae_eq hs c j G.dose k).symm.trans ?_
    filter_upwards with x
    have hm : centeredMap 0 b = specialMap b := by
      funext y
      simp only [centeredMap, sub_zero, zero_add]
    simp only [globalMomentKernel, b, centeredDenom, sub_zero, hm]
  refine (hl.compare hr he).congr fun n => ?_
  unfold tensorError
  apply integral_congr_ae
  filter_upwards [hg.localMoment_ae n c j.castSucc.castSucc k, hg.restrictedMoment_ae n c j k]
    with x hx hy
  exact congrArg (· ^ 2) (congrArg₂ (· - ·) hx.symm hy.symm)

variable {J : Type} [Finite J] (F : SpatialFamily (volume : Measure (Point 2)) J)

/-- Exact local recentering contributes a vanishing log contrast on
each masked sample, for any auxiliary family in the common noise space. -/
theorem local_log_zero (hK : RepresentsSeparatedMoments μ K)
    (hs : SimilarityCovariant Δ K) (c : G.CellIndex) (S : Finset G.CellIndex) (j : Fin 3) :
    LimL2Bound atTop (hg.jointReport F).sampleMeasure
      (fun n x =>
        let y := hg.localReadout F n c ((hg.jointReport F).maskedInput n S 0 x)
        Real.log (hg.restrictedDensity n c j y) -
          Real.log (hg.localDensity n c (Fin.castLE (show 3 ≤ 5 by decide) j) y)) 0 :=
  hg.local_log_zero_of_tensor F c S j (hg.tendsto_tensorError hK hs c j)

end UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds
end
