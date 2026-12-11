module

public import NonGaussianQFT.Binder
public import NonGaussianQFT.Bubble
public import NonGaussianQFT.Connected
public import NonGaussianQFT.GaussianMoment
public import NonGaussianQFT.RecordScale
public import NonGaussianQFT.Separation
public import NonzeroQFT.BalancedLimit
public import NonzeroQFT.AtlasUpperCube

/-! A fourth cumulant on the very same subsequence that carries the
Osterwalder–Schrader limit. The compact probe is used twice. First it detects a
uniform deficit on the lattice. Contact exclusion then moves the witness to
four distinct supports in the continuum. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open NonzeroQFT MeasureTheory Filter
open scoped Topology

/-- All the information on a single limit needed for both versions of
non-Gaussianity in the comparator. -/
structure FourthTangent (ν : CriticalState) (N : ℕ → ℕ) (μ : FieldLaw) : Prop where
  increasing : StrictMono N
  tangent : IsProbeTangent ν selectionProbe (inverseScale N) μ
  moments : ProbeMomentsConverge ν selectionProbe (inverseScale N) μ
  qft : IsQFTTangent ν μ
  deficit : mixedMoment μ (fun _ : Fin 4 => selectionProbe.test) <
    3 * mixedMoment μ (fun _ : Fin 2 => selectionProbe.test) ^ 2
  separated : ∃ g : Fin 4 → RealTest,
    (∀ i, HasCompactSupport (g i : OsterwalderSchraderAxiom.Point 2 → ℝ)) ∧
    Pairwise (fun i j => Disjoint (tsupport (g i : OsterwalderSchraderAxiom.Point 2 → ℝ))
      (tsupport (g j : OsterwalderSchraderAxiom.Point 2 → ℝ))) ∧ connectedMoment μ g ≠ 0

variable {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}

theorem FourthTangent.hasSeparatedConnectedMoment (h : FourthTangent ν N μ) :
    HasSeparatedConnectedMoment μ := by
  obtain ⟨g, _, hd, hne⟩ := h.separated
  exact ⟨4, g, by decide, hd, hne⟩

theorem FourthTangent.fourth_ne (h : FourthTangent ν N μ) :
    (∫ ω : TemperedField, (ω selectionProbe.test)^4 ∂μ.toMeasure) ≠
      3 * (∫ ω : TemperedField, (ω selectionProbe.test)^2 ∂μ.toMeasure)^2 := by
  simpa only [mixedMoment, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    h.deficit.ne

theorem FourthTangent.hasNonGaussianMarginal (h : FourthTangent ν N μ) :
    HasNonGaussianMarginal μ :=
  hasNonGaussianMarginal_of_fourth_ne (h.qft.2.1 _) h.fourth_ne

/-- A size-independent deficit survives extraction, with no change of
normalization on passing from convergence in law to convergence of moments. -/
theorem CriticalState.exists_fourthTangent_of_deficit (ν : CriticalState)
    (N : ℕ → ℕ) (hN : StrictMono N)
    (hb : ∀ j, IsBalancedSusceptibilityScale (boxSusceptibility ν) (N j))
    {d : ℝ} (hd : 0 < d)
    (hdef : ∀ j, let η := probeFieldLaw ν selectionProbe (inverseScale N j)
      mixedMoment η (fun _ : Fin 4 => selectionProbe.test) ≤
        3 * mixedMoment η (fun _ : Fin 2 => selectionProbe.test) ^ 2 - d) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw), StrictMono k ∧ FourthTangent ν (N ∘ k) μ := by
  obtain ⟨k, μ, hk, ht, hm, hpair, hbal⟩ := ν.exists_balanced_probeTangent_of_scales N hN hb
  have hseq := hN.comp hk
  have hp (j : ℕ) : 0 < (N ∘ k) j := (by decide : 0 < 2).trans_le (hbal j).two_le
  have hfour : mixedMoment μ (fun _ : Fin 4 => selectionProbe.test) <
      3 * mixedMoment μ (fun _ : Fin 2 => selectionProbe.test) ^ 2 := by
    have h₂ := (hm 2 (fun _ => selectionProbe.test)).2.2
    have h₄ := (hm 4 (fun _ => selectionProbe.test)).2.2
    have hle := le_of_tendsto_of_tendsto h₄
      (((h₂.pow 2).const_mul 3).sub_const d) (.of_forall fun j => hdef (k j))
    exact hle.trans_lt (sub_lt_self _ hd)
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν (N ∘ k) hp
  obtain ⟨l, hl, hle, M, hc⟩ := exists_ultrafilter_cutoffJointConvergence ht.1.1 hw
  let : l.NeBot := hl
  have hconv : CutoffJointConvergenceAlong ν.val selectionProbe (inverseScale (N ∘ k)) M l := hc
  have hrep := hconv.representsFieldMoments hle
    (Eventually.of_forall fun j => isMagnetizationAtMesh (ht.1.1 j)) hm
  have hno := noDiagonalMass_of_sqrt_susceptibility_ratio hp hseq.tendsto_atTop
    (fun j => (hbal j).past) hle hconv
  have hfuture : FutureSusceptibilitySquaredRatio ν (N ∘ k) := fun j => (hbal j).future
  have hdens := hconv.hasMeasurableSeparatedDensity_orderedMollifiedDensity hle ht
  have hg := ht.angularGrowth_of_pointwiseDecay hseq hp
    (hfuture.selectedPointwiseDecay hseq.tendsto_atTop)
  have hsep : SeparatedRotationInvariant M :=
    hg.rotation_invariant_on_separated_tests hdens hconv ht.1.1
  have hqft := ht.isQFTTangent_of_futureSquaredRatio_and_rotation hseq.tendsto_atTop hp hm hpair
    hfuture (hsep.properRotationMoments hno hrep)
  refine ⟨k, μ, hk, hseq, ht, hm, hqft, hfour, ?_⟩
  obtain ⟨g, hgc, hdis, hne⟩ := hconv.exists_separated_fourth_ne_wick hle ht hrep hno
    selectionProbe_compact hfour.ne
  refine ⟨g, hgc, hdis, ?_⟩
  rw [connectedMoment_four μ hqft.2.1 g]
  exact fun he => hne (by linarith only [he])

/-- Sufficient lattice inputs for both non-Gaussianity assertions. -/
theorem CriticalState.exists_fourthTangent_of_lattice_bounds (ν : CriticalState)
    (hgrowth : HasSupervolumeSusceptibility ν) (hcumulant : HasFourthCumulantBound ν) :
    ∃ (N : ℕ → ℕ) (μ : FieldLaw), FourthTangent ν N μ := by
  obtain ⟨δ, hδ, hδ', hrec⟩ := hgrowth
  obtain ⟨B, _, hB⟩ := exists_boxSusceptibility_quadratic_upper ν
  obtain ⟨N, hN, hr⟩ := exists_balanced_susceptibility_record (boxSusceptibility ν)
    (fun n _ => ν.boxSusceptibility_pos n) ⟨B, hB⟩ δ hδ hδ' hrec
  obtain ⟨C, hC, hbound⟩ := ν.exists_bubble_bound_of_record hδ
  obtain ⟨d, hd, hdef⟩ := hcumulant.exists_probe_deficit hC
  obtain ⟨k, μ, _, hμ⟩ := ν.exists_fourthTangent_of_deficit N hN (fun j => (hr j).1) hd
    (fun j => hdef _ (hr j).1.two_le (hbound _ (hr j).1.two_le (hr j).2))
  exact ⟨N ∘ k, μ, hμ⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
