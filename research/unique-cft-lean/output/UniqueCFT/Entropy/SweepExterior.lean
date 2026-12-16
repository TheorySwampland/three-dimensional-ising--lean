module

public import UniqueCFT.Entropy.Strip.Depth
public import UniqueCFT.Entropy.Pinned.Finite

/-! Comparing the mutual information of finite separated regions with
the exterior information of a surrounding buffer. Purity is only invoked
on finite volumes, before passage to the infinite-region entropy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open MeasureTheory Filter
open scoped Topology
variable {ι : Type*} [DecidableEq ι]

/-- Mutual information can be bounded by putting the first region inside
a larger window and extending the second to the full exterior. -/
def ExteriorMonotone (S : Finset ι → ℝ) : Prop :=
  ∀ A B U V, A ⊆ U → U ⊆ V → Disjoint B V →
    S A + S B - S (A ∪ B) ≤ S U + S V - S (V \ U)

private theorem finite_exterior_bound (ν : ProbabilityMeasure (ι → Bool))
    {A B U V W : Finset ι} (ha : A ⊆ U) (hu : U ⊆ V) (hd : Disjoint B V)
    (hv : V ⊆ W) (hb : B ⊆ W) :
    finiteEntropy ν W A + finiteEntropy ν W B - finiteEntropy ν W (A ∪ B) ≤
      finiteEntropy ν W U + finiteEntropy ν W V - finiteEntropy ν W (V \ U) := by
  have hu' := hu.trans hv
  have ha' := ha.trans hu'
  have he := (Pinned.finite_inter_submodular ν W).cmi_mono (B := ∅)
    ha (Finset.subset_sdiff.mpr ⟨hb,hd⟩) (disjoint_sdiff_self_right.mono_left hu)
  rw [← finiteEntropy_exterior ν hu hv]
  simp only [cmi, Finset.union_empty, Finset.empty_union, Finset.empty_inter, finiteEntropy_empty,
    sub_zero, Finset.inter_eq_left.mpr ha', Finset.inter_eq_left.mpr hu',
    Finset.inter_eq_left.mpr hb, Finset.inter_eq_left.mpr (Finset.union_subset ha' hb),
    Finset.inter_eq_left.mpr (show W \ V ⊆ W from Finset.sdiff_subset),
    Finset.inter_eq_left.mpr (Finset.union_subset hu' (show W \ V ⊆ W from Finset.sdiff_subset))]
    at he ⊢
  exact he

/-- The inequality for the square-root state of an arbitrary binary law.
Only entropies of fixed finite regions occur in the limiting expression. -/
theorem regionEntropy_exteriorMonotone (ν : ProbabilityMeasure (ι → Bool)) :
    ExteriorMonotone (regionEntropy ν) := by
  intro A B U V ha hu hd
  apply le_of_tendsto_of_tendsto
    (((tendsto_finiteEntropy ν A).add (tendsto_finiteEntropy ν B)).sub
      (tendsto_finiteEntropy ν (A ∪ B)))
    (((tendsto_finiteEntropy ν U).add (tendsto_finiteEntropy ν V)).sub
      (tendsto_finiteEntropy ν (V \ U)))
  filter_upwards [eventually_ge_atTop V, eventually_ge_atTop B] with W hv hb
  exact finite_exterior_bound ν ha hu hd hv hb

namespace Sweep

open Set

/-- Mutual information averaged with a common orientation and displacement.
For normalized entropy this is the unconditional two-window information. -/
def mutualCost (S : Finset Site → ℝ) (A B : Set ℂ) : ℝ :=
  average S A + average S B - average S (A ∪ B)

theorem sites_disjoint {A B : Set ℂ} (ha : Window A) (hb : Window B)
    (hd : Disjoint A B) (ω : Circle × ℂ) : Disjoint (sites ω A) (sites ω B) :=
  Finset.disjoint_left.mpr fun _ hi hj =>
    Set.disjoint_left.mp hd ((mem_sites ha.bounded).mp hi) ((mem_sites hb.bounded).mp hj)

theorem mutualCost_le_exteriorCost {S : Finset Site → ℝ} (he : ExteriorMonotone S)
    {A B U V : Set ℂ} (ha : Window A) (hb : Window B) (hu : Window U) (hv : Window V)
    (ha' : A ⊆ U) (hu' : U ⊆ V) (hd : Disjoint B V) :
    mutualCost S A B ≤ exteriorCost S U V := by
  have hi : Integrable (fun ω => S (sites ω A) + S (sites ω B)) law :=
    (integrable_sites S ha).add (integrable_sites S hb)
  have hj : Integrable (fun ω => S (sites ω U) + S (sites ω V)) law :=
    (integrable_sites S hu).add (integrable_sites S hv)
  have h1 := integrable_sites S (ha.union hb)
  have h2 := integrable_sites S (hv.sdiff hu)
  unfold mutualCost exteriorCost average
  rw [← integral_add (integrable_sites S ha) (integrable_sites S hb),
    ← integral_add (integrable_sites S hu) (integrable_sites S hv),
    ← integral_sub hi h1, ← integral_sub hj h2]
  apply integral_mono (hi.sub h1) (hj.sub h2)
  intro ω
  simp only [Pi.sub_apply, sites_union ha.bounded hb.bounded, sites_sdiff hv.bounded hu.bounded]
  exact he _ _ _ _ (sites_mono hu.bounded ha' ω) (sites_mono hv.bounded hu' ω)
    (sites_disjoint hb hv hd ω)

end Sweep
end UniqueCFT.Entropy
end
