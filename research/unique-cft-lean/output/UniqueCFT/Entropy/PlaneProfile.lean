module

public import UniqueCFT.Entropy.StatePinConvergence
public import UniqueCFT.Entropy.Pinned.Profile

/-!
# Averaging conditional entropies in the thermodynamic limit

Both the branch probabilities and the conditional density matrices vary
with the box. The limits below use the true outcome probabilities, and do
not require positive limiting mass for every outcome.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pinned

open Filter MeasureTheory
open scoped Topology

variable {ι I : Type*} [DecidableEq ι] {ν : ProbabilityMeasure (ι → Bool)}
    {μ : I → ProbabilityMeasure (ι → Bool)} {U : I → Finset ι} {l : Filter I}
    {Z A B : Finset ι}

/-- Entropy of the unmeasured sites of A after reading Z in the
infinite field, averaged over the classical results. -/
def regionProfile (ν : ProbabilityMeasure (ι → Bool)) (Z A : Finset ι) : ℝ :=
  ∑ p : Pattern Z, weight ν p * regionEntropy (PinnedLaw ν p) (A \ Z)

@[simp] theorem regionProfile_empty (ν : ProbabilityMeasure (ι → Bool)) (Z : Finset ι) :
    regionProfile ν Z ∅ = 0 := by
  simp [regionProfile]

@[simp] theorem regionProfile_unpinned (ν : ProbabilityMeasure (ι → Bool)) (A : Finset ι) :
    regionProfile ν ∅ A = regionEntropy ν A := by
  simp only [regionProfile, pinned_empty, Finset.sdiff_empty, ← Finset.sum_mul,
    sum_weight, one_mul]

theorem regionProfile_nonneg (ν : ProbabilityMeasure (ι → Bool)) (Z A : Finset ι) :
    0 ≤ regionProfile ν Z A :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (weight_nonneg _ _) (regionEntropy_nonneg _ _)

theorem regionProfile_info_eq_average (ν : ProbabilityMeasure (ι → Bool))
    (ha : Disjoint Z A) (hb : Disjoint Z B) :
    Partition.info (regionProfile ν) Z A B = ∑ p : Pattern Z,
      weight ν p * cmi (regionEntropy (PinnedLaw ν p)) A ∅ B := by
  have hab := Finset.disjoint_union_right.mpr ⟨ha, hb⟩
  simp only [Partition.info, cmi, Finset.union_empty, Finset.empty_union, regionProfile_empty,
    regionEntropy_empty, sub_zero]
  simp only [regionProfile, Finset.sdiff_eq_self_of_disjoint ha.symm,
    Finset.sdiff_eq_self_of_disjoint hb.symm, Finset.sdiff_eq_self_of_disjoint hab.symm,
    mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]

theorem profile_exterior {ν : ProbabilityMeasure (ι → Bool)} {T : Finset ι}
    (hab : A ⊆ B) (hb : B ⊆ T \ Z) :
    Partition.info (profile ν T) Z A ((T \ Z) \ B) =
      profile ν T Z A + profile ν T Z B - profile ν T Z (B \ A) := by
  rw [info_eq_average ν (hab.trans hb) Finset.sdiff_subset,
    profile_of_subset ν (hab.trans hb), profile_of_subset ν hb,
    profile_of_subset ν (Finset.sdiff_subset.trans hb)]
  simp only [finiteEntropy_exterior _ hab hb, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]

variable (hm : ExteriorMixing μ U l) (hc : CylinderConverges μ l ν) (hU : Tendsto U l atTop)
include hm hc hU

theorem tendsto_profile (Z A : Finset ι) :
    Tendsto (fun i => profile (μ i) (U i) Z A) l (𝓝 (regionProfile ν Z A)) := by
  refine (tendsto_finsetSum Finset.univ fun p _ =>
    hm.tendsto_weighted_entropy_pinned hc hU (s := A \ Z) disjoint_sdiff_self_right p).congr' ?_
  filter_upwards [hU.eventually (eventually_ge_atTop A)] with i hi
  have he : A ∩ (U i \ Z) = A \ Z := by
    ext j
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hi h.1, h.2⟩⟩
  simp only [profile, he]

theorem tendsto_info (Z A B : Finset ι) :
    Tendsto (fun i => Partition.info (profile (μ i) (U i)) Z A B) l
      (𝓝 (Partition.info (regionProfile ν) Z A B)) := by
  simp only [Partition.info, cmi, Finset.union_empty, Finset.empty_union, profile_empty,
    regionProfile_empty, sub_zero]
  exact ((tendsto_profile hm hc hU Z A).add (tendsto_profile hm hc hU Z B)).sub
    (tendsto_profile hm hc hU Z (A ∪ B))

theorem tendsto_info_exterior (hab : A ⊆ B) (hd : Disjoint Z B) :
    Tendsto (fun i => Partition.info (profile (μ i) (U i)) Z A ((U i \ Z) \ B)) l
      (𝓝 (regionProfile ν Z A + regionProfile ν Z B - regionProfile ν Z (B \ A))) := by
  refine (((tendsto_profile hm hc hU Z A).add (tendsto_profile hm hc hU Z B)).sub
    (tendsto_profile hm hc hU Z (B \ A))).congr' ?_
  filter_upwards [hU.eventually (eventually_ge_atTop B)] with i hi
  exact (profile_exterior hab (Finset.subset_sdiff.mpr ⟨hi, hd.symm⟩)).symm

end UniqueCFT.Entropy.Pinned
end
