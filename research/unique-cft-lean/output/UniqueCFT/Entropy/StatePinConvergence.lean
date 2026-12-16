module

public import UniqueCFT.Entropy.StatePinTrace
public import UniqueCFT.Entropy.StateConvergence

/-!
# Local convergence after reading finitely many spins

Taking a fixed diagonal block commutes with the thermodynamic limit.
For a positive limiting branch one may divide by its weight. For weighted
entropies the dimension bound handles every vanishing branch as well.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open MeasureTheory Filter
open scoped Topology

variable {ι I : Type*} [DecidableEq ι] {ν : ProbabilityMeasure (ι → Bool)}
    {μ : I → ProbabilityMeasure (ι → Bool)} {U : I → Finset ι} {l : Filter I}
    {k s t : Finset ι}

namespace ExteriorMixing

variable (hm : ExteriorMixing μ U l) (hc : CylinderConverges μ l ν) (hU : Tendsto U l atTop)
include hm hc hU

theorem tendsto_reduction_pinned (hd : Disjoint k s) (p : Pattern k)
    (hp : weight ν p ≠ 0) :
    Tendsto (fun i => reduction (PinnedLaw (μ i) p) s ((U i \ k) \ s))
      l (𝓝 (localState (PinnedLaw ν p) s)) := by
  refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y => ?_
  have hw : Tendsto (fun i => weight (μ i) p) l (𝓝 (weight ν p)) := hc _ _
  have ht := hm.tendsto_reduction_apply hc hU ((split hd rfl).symm (p, x))
    ((split hd rfl).symm (p, y))
  have h := ht.div hw hp
  rw [← weight_mul_localState_pinned ν hd rfl p x y, mul_div_cancel_left₀ _ hp] at h
  refine h.congr' ?_
  filter_upwards [hw.eventually_ne hp] with i hi
  exact (congrArg (· / weight (μ i) p) (weight_mul_reduction_pinned
    (μ i) (U i) hd rfl p x y).symm).trans (mul_div_cancel_left₀ _ hi)

theorem tendsto_entropy_pinned (hd : Disjoint k s) (p : Pattern k) (hp : weight ν p ≠ 0) :
    Tendsto (fun i => finiteEntropy (PinnedLaw (μ i) p) (U i \ k) s) l
      (𝓝 (regionEntropy (PinnedLaw ν p) s)) :=
  tendsto_entropy (hm.tendsto_reduction_pinned hc hU hd p hp)
    (Eventually.of_forall fun _ => (reduction_posSemidef _ _ _).isHermitian)
    (localState_posSemidef _ _).isHermitian

theorem tendsto_weighted_entropy_pinned (hd : Disjoint k s) (p : Pattern k) :
    Tendsto (fun i => weight (μ i) p * finiteEntropy (PinnedLaw (μ i) p) (U i \ k) s)
      l (𝓝 (weight ν p * regionEntropy (PinnedLaw ν p) s)) := by
  have hw : Tendsto (fun i => weight (μ i) p) l (𝓝 (weight ν p)) := hc _ _
  by_cases hp : weight ν p = 0
  · have hlim := hw.mul_const (Real.log (Fintype.card (Pattern s)))
    rw [hp, zero_mul] at hlim ⊢
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    · intro i
      exact mul_nonneg (weight_nonneg _ _)
        (entropy_nonneg (reduction_posSemidef _ _ _) (reduction_trace _ _ _))
    · intro i
      exact mul_le_mul_of_nonneg_left
        (entropy_le_log_card (reduction_posSemidef _ _ _) (reduction_trace _ _ _))
        (weight_nonneg _ _)
  exact hw.mul (hm.tendsto_entropy_pinned hc hU hd p hp)

theorem tendsto_exterior_pinned (hst : s ⊆ t) (hd : Disjoint k t)
    (p : Pattern k) (hp : weight ν p ≠ 0) :
    Tendsto (fun i => cmi (finiteEntropy (PinnedLaw (μ i) p) (U i \ k))
      s ∅ ((U i \ k) \ t)) l
      (𝓝 (regionEntropy (PinnedLaw ν p) s + regionEntropy (PinnedLaw ν p) t -
        regionEntropy (PinnedLaw ν p) (t \ s))) := by
  have h₁ := hm.tendsto_entropy_pinned hc hU (hd.mono_right hst) p hp
  have h₂ := hm.tendsto_entropy_pinned hc hU hd p hp
  have h₃ := hm.tendsto_entropy_pinned hc hU
    (hd.mono_right (Finset.sdiff_subset (t := s))) p hp
  refine ((h₁.add h₂).sub h₃).congr' ?_
  filter_upwards [hU.eventually (eventually_ge_atTop t)] with i hi
  exact (finiteEntropy_exterior _ hst (Finset.subset_sdiff.mpr ⟨hi, hd.symm⟩)).symm

end ExteriorMixing
end UniqueCFT.Entropy
end
