module

public import NonzeroQFT.InsertionPointOperator
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Strong convergence of the spectral cutoff on the insertion domain. -/

@[expose] public section
noncomputable section

open Filter Hilbert6.Spectral.Unbounded MeasureTheory Set
open scoped Topology

namespace NonzeroQFT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-- The bounded spectral truncations converge on the domain of a self-adjoint insertion. -/
theorem tendsto_insertionSpectralCutoff (hA : IsSelfAdjoint A) (v : A.domain) :
    Tendsto (fun R : ℝ => insertionSpectralCutoff hA R v) atTop (𝓝 (A v)) := by
  let μ := (spectralMeasure hA).assoc (v : H)
  let f (s : ℝ) : ℝ := |s| ^ 2
  let S (R : ℝ) := {s : ℝ | R < |s|}
  have hS (R : ℝ) : MeasurableSet (S R) := measurableSet_lt measurable_const continuous_abs.measurable
  have hf : Integrable f μ := by
    have hv : (v : H) ∈ integralDomain (spectralMeasure hA) (fun s : ℝ => (s : ℂ)) :=
      domain_eq_integralDomain_spectralMeasure hA ▸ v.property
    simpa [f, Real.norm_eq_abs] using
      ((mem_integralDomain (spectralMeasure hA)).1 hv).integrable_norm_pow (p := 2) two_ne_zero
  have hlim : Tendsto (fun R : ℝ => ∫ s, (S R).indicator f s ∂μ) atTop
      (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence f ?_ ?_ hf ?_
    · exact Eventually.of_forall fun R => hf.aestronglyMeasurable.indicator (hS R)
    · refine Eventually.of_forall fun R => ae_of_all _ fun s => ?_
      by_cases hs : s ∈ S R
      · rw [indicator_of_mem hs, Real.norm_of_nonneg (sq_nonneg _)]
      · rw [indicator_of_notMem hs, norm_zero]
        exact sq_nonneg _
    · refine ae_of_all _ fun s => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop |s|] with R hR
      exact (indicator_of_notMem (not_lt.mpr hR) f).symm
  have hsq : Tendsto (fun R : ℝ => ‖A v - insertionSpectralCutoff hA R v‖ ^ 2) atTop (𝓝 0) := by
    rw [integral_zero] at hlim
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [norm_sub_insertionSpectralCutoff_sq hA hR v, integral_indicator (hS R)]
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _), norm_sub_rev (A v) _]
    using (Real.continuous_sqrt.tendsto 0).comp hsq

/-- The same convergence, stated for a pair in the graph of the insertion. -/
theorem tendsto_insertionSpectralCutoff_of_mem_graph (hA : IsSelfAdjoint A) {v w : H}
    (hx : (v, w) ∈ A.graph) :
    Tendsto (fun R : ℝ => insertionSpectralCutoff hA R v) atTop (𝓝 w) := by
  obtain ⟨v', hv, hw⟩ := A.mem_graph_iff.mp hx
  simpa only [hv, hw] using tendsto_insertionSpectralCutoff hA v'

end NonzeroQFT

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open OsterwalderSchraderAxiom

variable {μ : FieldLaw} {M : MomentDistribution} {K : CorrelationKernel} {i : Fin 3} {t : ℝ}
    {OS : Datum μ (coordinateFieldMirror i)} {hM : RepresentsFieldMoments μ M}
    {hK : HasMeasurableSeparatedDensity M K}
    {hc : ∀ n, ContinuousOn (K n) {x | Function.Injective x}} {ht : 0 < t}

/-- Applying the cutoffs to a real point-orbit vector converges to the next iterate. -/
theorem PointInsertion.tendsto_spectralCutoff_pointOrbit
    (A : PointInsertion OS hM hK hc ht) {k : ℕ} (x : Config 2 k)
    (hx : ∀ j, 0 < x j i) (hxi : Function.Injective x) (n : ℕ) :
    Tendsto (fun R : ℝ => NonzeroQFT.insertionSpectralCutoff A.selfAdjoint R
      (pointOrbit OS hM hK hc ht x hx hxi n)) atTop
      (𝓝 (pointOrbit OS hM hK hc ht x hx hxi (n + 1))) :=
  NonzeroQFT.tendsto_insertionSpectralCutoff_of_mem_graph A.selfAdjoint (A.graph_orbit x hx hxi n)

/-- Any representative of the original point word has the same first cutoff limit. -/
theorem PointInsertion.tendsto_spectralCutoff_of_isPointWord
    (A : PointInsertion OS hM hK hc ht) {k : ℕ} (x : Config 2 k)
    (hx : ∀ j, 0 < x j i) (hxi : Function.Injective x) {w : Hilbert OS}
    (hw : IsPointWord OS x w) :
    Tendsto (fun R : ℝ => NonzeroQFT.insertionSpectralCutoff A.selfAdjoint R w) atTop
      (𝓝 (pointOrbit OS hM hK hc ht x hx hxi 1)) := by
  rw [hw.eq (isPointWord_pointOrbit_zero OS hM hK hc ht x hx hxi) hx]
  exact A.tendsto_spectralCutoff_pointOrbit x hx hxi 0

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
