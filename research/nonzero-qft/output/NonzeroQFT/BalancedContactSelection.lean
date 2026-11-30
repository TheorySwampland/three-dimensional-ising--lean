module

public import NonzeroQFT.BalancedContactWitness
public import NonzeroQFT.HermiteCompactness
public import NonzeroQFT.WickGrowth
public import NonzeroQFT.CurrentStep
public import NonzeroQFT.OS
public import NonzeroQFT.MomentWeighted

/-! Positive reflected moments and compactness on a prescribed sequence of susceptibility scales. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory Filter OsterwalderSchraderAxiom
open scoped Topology

/-- Given an eventual outer-shell mass bound, extract a tangent and pass the single
uniformly positive test pairing to it. Returning the index map keeps every bound of the
prescribed scales on this same subsequence. -/
theorem CriticalState.exists_positive_probeTangent_subsequence_of_half_ratio
    (ν : CriticalState) (N : ℕ → ℕ) (hN : StrictMono N) (hp : ∀ j, 0 < N j)
    (hhalf : ∀ᶠ j in atTop, boxSusceptibility ν (N j / 2) / boxSusceptibility ν (N j) ≤ 3/4) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw), StrictMono k ∧
      IsProbeTangent ν selectionProbe (inverseScale (N ∘ k)) μ ∧
      ProbeMomentsConverge ν selectionProbe (inverseScale (N ∘ k)) μ ∧ HasPositiveReflectedPairing μ := by
  obtain ⟨f,ε,hcomp,hpos,hε,hpair⟩ := exists_selection_pair_lower_bound_three_quarters ν
  obtain ⟨k,μ,hk,ht⟩ := ν.exists_probeTangent_inverseScale N hN hp
  have hNk (j : ℕ) : 0 < (N ∘ k) j := hp (k j)
  have hg := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν (N ∘ k) hNk
  have hm := ht.probeMomentsConverge (hg.uniformProbeMomentBounds ht.1.1)
  refine ⟨k,μ,hk,ht,hm,f,hcomp,hpos,hε.trans_le ?_⟩
  have hlim : Tendsto (fun j => ∫ ω : TemperedField, ω (reflectTest f) * ω f
      ∂(probeFieldLaw ν selectionProbe (inverseScale (N ∘ k) j)).toMeasure) atTop
      (𝓝 (∫ ω : TemperedField, ω (reflectTest f) * ω f ∂μ.toMeasure)) := by
    simpa only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, inverseScale, Function.comp_apply] using (hm 2 ![reflectTest f, f]).2.2
  apply ge_of_tendsto hlim
  filter_upwards [(hN.comp hk).tendsto_atTop.eventually_ge_atTop 16, hk.tendsto_atTop.eventually hhalf]
    with j hj hratio
  exact hpair (N (k j)) hj (isMagnetizationAtMesh (ht.1.1 j)) hratio

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
