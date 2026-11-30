module

public import NonzeroQFT.BalancedContactSelection
public import NonzeroQFT.BalancedContactMass
public import NonzeroQFT.BalancedScale
public import NonzeroQFT.SelectedLimit

/-! The joint moment limit at balanced susceptibility scales has no contact mass and
retains a positive reflected pairing together with control of every larger scale. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open NonzeroQFT MeasureTheory Filter OsterwalderSchraderAxiom

/-- Small-scale susceptibility control with exponent one half excludes contact mass
in every arity of any joint moment limit on the same sequence. -/
theorem noDiagonalMass_of_sqrt_susceptibility_ratio {ν : CriticalState} {N : ℕ → ℕ}
    (hp : ∀ j, 0 < N j) (htop : Tendsto N atTop atTop)
    (hr : ∀ j r : ℕ, 0 < r → r ≤ N j →
      boxSusceptibility ν r / boxSusceptibility ν (N j) ≤ Real.sqrt ((r : ℝ) / N j))
    {l : Filter ℕ} [l.NeBot] {M : MomentDistribution} (hle : l ≤ atTop)
    (hc : CutoffJointConvergenceAlong ν.val selectionProbe (inverseScale N) M l) : NoDiagonalMass M := by
  apply hc.noDiagonalMass hle (fun j => inv_pos.mpr (Nat.cast_pos.mpr (hp j)))
  exact fun n R _ hε => (hasFreeBoxWickBound criticalBeta_nonneg).compactContactExclusion_sqrt
    ν N hp htop hr n R hε

/-- A growing sequence of balanced radii has a common tangent, with its original
past and future bounds retained at every selected radius. -/
theorem CriticalState.exists_balanced_probeTangent_of_scales (ν : CriticalState)
    (N : ℕ → ℕ) (hN : StrictMono N) (hbal : ∀ j, IsBalancedSusceptibilityScale (boxSusceptibility ν) (N j)) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw), StrictMono k ∧
      IsProbeTangent ν selectionProbe (inverseScale (N ∘ k)) μ ∧
      ProbeMomentsConverge ν selectionProbe (inverseScale (N ∘ k)) μ ∧ HasPositiveReflectedPairing μ ∧
      ∀ j, IsBalancedSusceptibilityScale (boxSusceptibility ν) ((N ∘ k) j) := by
  have hp (j) : 0 < N j := (by decide : 0 < 2).trans_le (hbal j).two_le
  obtain ⟨k,μ,hk,ht,hm,hpair⟩ := ν.exists_positive_probeTangent_subsequence_of_half_ratio N hN hp
    (Eventually.of_forall fun j => (hbal j).half_ratio)
  exact ⟨k,μ,hk,ht,hm,hpair,fun j => hbal (k j)⟩

/-- A linear lower bound at large radii and a quadratic upper bound suffice to select
balanced scales carrying a nonzero field tangent. -/
theorem CriticalState.exists_balanced_probeTangent (ν : CriticalState)
    (hlower : ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, c * (n : ℝ) ≤ boxSusceptibility ν n)
    (hupper : ∃ C : ℝ, ∀ n : ℕ, 0 < n → boxSusceptibility ν n ≤ C * (n : ℝ)^2) :
    ∃ (N : ℕ → ℕ) (μ : FieldLaw), StrictMono N ∧ (∀ j, 0 < N j) ∧
      IsProbeTangent ν selectionProbe (inverseScale N) μ ∧
      ProbeMomentsConverge ν selectionProbe (inverseScale N) μ ∧ HasPositiveReflectedPairing μ ∧
      ∀ j, IsBalancedSusceptibilityScale (boxSusceptibility ν) (N j) := by
  obtain ⟨N,hN,_,hbal⟩ := exists_balanced_susceptibility_scale (boxSusceptibility ν)
    (fun j _ => ν.boxSusceptibility_pos j) hlower hupper
  obtain ⟨k,μ,hk,ht,hm,hpair,hb⟩ := ν.exists_balanced_probeTangent_of_scales N hN hbal
  exact ⟨N ∘ k,μ,hN.comp hk,fun j => (by decide : 0 < 2).trans_le (hb j).two_le,ht,hm,hpair,hb⟩

/-- The same field limit has a joint distribution free of contact mass. All larger-radius
susceptibility inequalities still apply on the scale sequence producing the field and
the joint limit. -/
theorem CriticalState.exists_balanced_jointLimit (ν : CriticalState)
    (hlower : ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, c * (n : ℝ) ≤ boxSusceptibility ν n)
    (hupper : ∃ C : ℝ, ∀ n : ℕ, 0 < n → boxSusceptibility ν n ≤ C * (n : ℝ)^2) :
    ∃ (N : ℕ → ℕ) (μ : FieldLaw) (M : MomentDistribution) (l : Filter ℕ),
      l.NeBot ∧ l ≤ atTop ∧ StrictMono N ∧ (∀ j, 0 < N j) ∧
      (∀ j, IsBalancedSusceptibilityScale (boxSusceptibility ν) (N j)) ∧
      IsProbeTangent ν selectionProbe (inverseScale N) μ ∧
      ProbeMomentsConverge ν selectionProbe (inverseScale N) μ ∧ HasPositiveReflectedPairing μ ∧
      CutoffJointConvergenceAlong ν.val selectionProbe (inverseScale N) M l ∧
      RepresentsFieldMoments μ M ∧ NoDiagonalMass M := by
  obtain ⟨N,μ,hN,hp,ht,hm,hpair,hbal⟩ := ν.exists_balanced_probeTangent hlower hupper
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hp
  obtain ⟨l,hl,hle,M,hc⟩ := exists_ultrafilter_cutoffJointConvergence ht.1.1 hw
  let : l.NeBot := hl
  have hconv : CutoffJointConvergenceAlong ν.val selectionProbe (inverseScale N) M l := hc
  exact ⟨N,μ,M,l,hl,hle,hN,hp,hbal,ht,hm,hpair,hconv,
    hconv.representsFieldMoments hle (Eventually.of_forall fun j => isMagnetizationAtMesh (ht.1.1 j)) hm,
    noDiagonalMass_of_sqrt_susceptibility_ratio hp hN.tendsto_atTop (fun j => (hbal j).past) hle hconv⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
