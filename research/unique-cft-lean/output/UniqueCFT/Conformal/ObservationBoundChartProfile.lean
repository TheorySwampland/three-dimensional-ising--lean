module

public import UniqueCFT.Conformal.ObservationBoundChartSample
public import UniqueCFT.Conformal.ObservationBoundChartKernel

/-! The exact local and restricted global signals are represented by
sampled chart kernels in their common physical coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Tiling Sampling Overlap

/-- Equality of spatial representatives on a window extends from site
vectors to arbitrary finite linear spin sums. -/
theorem Signal.linear_restrict {X I T : Type*} [MeasurableSpace X] [Fintype I]
    {ρ : Measure X} {D : Set X} {V : Submodule ℝ (Lp ℝ 2 (ρ.restrict D))}
    {W : Submodule ℝ (Lp ℝ 2 ρ)} {u : I → V} {v : I → W}
    (h : ∀ i, ⇑(u i).val =ᵐ[ρ.restrict D] ⇑(v i).val)
    (σ : I → T → ℝ) (t : T) :
    ⇑(Signal.linear u σ t).val =ᵐ[ρ.restrict D] ⇑(Signal.linear v σ t).val := by
  let A i := σ i t • (u i).val
  let B i := σ i t • (v i).val
  have ha : ∀ᵐ x ∂ρ.restrict D, ∀ i, A i x = B i x := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [h i, Lp.coeFn_smul (σ i t) (u i).val,
      ae_restrict_of_ae (Lp.coeFn_smul (σ i t) (v i).val)] with x hx hu hv
    change (σ i t • (u i).val) x = (σ i t • (v i).val) x
    rw [hu, hv, Pi.smul_apply, Pi.smul_apply, hx]
  simp only [Signal.linear, Submodule.coe_sum, Submodule.coe_smul_of_tower]
  filter_upwards [ha, Lp.coeFn_finsetSum Finset.univ A,
    ae_restrict_of_ae (Lp.coeFn_finsetSum Finset.univ B)] with x hx hu hv
  change (∑ i, A i) x = (∑ i, B i) x
  rw [hu, hv, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hx i

namespace Spin.AlignedGrid.ChartBounds

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    (hg : G.ChartBounds)

theorem restrictedSignal_ae (n : ℕ) (c : G.CellIndex) (j : Fin 3) (σ : SpinConfiguration) :
    ⇑(hg.restrictedSignal n c j (pattern (G.sites n) σ)).val
      =ᵐ[volume.restrict (G.chartWindow c)] spinSignal ν p (G.sampler n) G.dose Δ (signedStep s.h j) σ := by
  have hu (i : ↥(G.sites n)) :
      ⇑(hg.restrictedSite n c j i).val =ᵐ[volume.restrict (G.chartWindow c)]
        ⇑(G.basic.site n j i).val :=
    (hg.restrictedSite_ae n c j i).trans (ae_restrict_of_ae (G.basic.signalVectors n j i).symm)
  exact (Signal.linear_restrict hu value (pattern (G.sites n) σ)).trans
    (ae_restrict_of_ae (G.basic.signal_ae n j σ))

/-- The local signal's physical order-k kernel, with arbitrary fixed
placement of the window relative to layer interfaces. -/
theorem localMoment_ae (n : ℕ) (c : G.CellIndex) (j : Fin 5) (k : ℕ) :
    (fun x : Config 2 k => weightedMoment (mass ν (G.sites n)) 1
      (fun τ => (hg.localSignal n c j τ).val) x)
      =ᵐ[Measure.pi (fun _ => volume.restrict (G.chartWindow c))]
    sampledChartKernel ν p (G.sampler n) G.dose Δ (G.centerAt c) (G.chartParameter c j) k := by
  have : IsFiniteMeasure (volume.restrict (G.chartWindow c)) :=
    isFiniteMeasure_restrict.mpr (isCompact_window _ _ _).measure_lt_top.ne
  exact weightedMoment_sampledChartKernel _ _ _ _ G.compactDose.measurable
    (fun τ => (hg.localSignal n c j τ).val) (fun _ => (Lp.stronglyMeasurable _).measurable)
    (hg.localSignal_ae n c j) k

theorem restrictedMoment_ae (n : ℕ) (c : G.CellIndex) (j : Fin 3) (k : ℕ) :
    (fun x : Config 2 k => weightedMoment (mass ν (G.sites n)) 1
      (fun τ => (hg.restrictedSignal n c j τ).val) x)
      =ᵐ[Measure.pi (fun _ => volume.restrict (G.chartWindow c))]
    sampledChartKernel ν p (G.sampler n) G.dose Δ 0 (timeParameter (signedStep s.h j)) k := by
  have : IsFiniteMeasure (volume.restrict (G.chartWindow c)) :=
    isFiniteMeasure_restrict.mpr (isCompact_window _ _ _).measure_lt_top.ne
  refine weightedMoment_sampledChartKernel _ _ _ _ G.compactDose.measurable
    (fun τ => (hg.restrictedSignal n c j τ).val) (fun _ => (Lp.stronglyMeasurable _).measurable)
    (fun σ => ?_) k
  filter_upwards [hg.restrictedSignal_ae n c j σ] with x hx
  simp only [hx, spinSignal, centeredDenom, centeredMap, zero_add, sub_zero]

end Spin.AlignedGrid.ChartBounds

end UniqueCFT.Observation
end
