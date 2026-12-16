module

public import UniqueCFT.Entropy.PlaneRecordLoss
public import UniqueCFT.Lattice.PlanePinConvergence

/-! A gain estimate in the finite pinned boxes controls the cost of
removing a common classical record in the actual critical plane. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Entropy
open QFTModel.Ising3D (CriticalState)
open scoped Topology

variable (ν : CriticalState) {Z E A B : Finset PlaneSite} {D : ℝ}

theorem planeProfile_drop_le_of_gain (hZE : Disjoint Z E) (hA : Disjoint (Z ∪ E) A)
    (h : ∀ᶠ n in atTop, ∀ (hk : Z ⊆ planeBox n) (p : Pattern Z),
      Pinned.gain (planePinnedLaw hk p) (planeBox n \ Z) E A ≤ D) :
    Pinned.regionProfile (planeLaw ν) Z A - Pinned.regionProfile (planeLaw ν) (Z ∪ E) A ≤ D := by
  apply le_of_tendsto ((tendsto_planeProfile ν Z A).sub (tendsto_planeProfile ν (Z ∪ E) A))
  filter_upwards [h, tendsto_planeBox.eventually (eventually_ge_atTop Z),
    tendsto_planeBox.eventually (eventually_ge_atTop E),
    tendsto_planeBox.eventually (eventually_ge_atTop A)] with n hn hz he ha
  refine Pinned.profile_drop_le _ (Finset.subset_sdiff.mpr ⟨he, hZE.symm⟩)
    (Finset.subset_sdiff.mpr ⟨ha, hA.symm⟩) fun p _ => ?_
  rw [← planePinnedLaw_eq hz]
  exact hn hz p

theorem planeProfile_drop_nonneg (hZE : Disjoint Z E) (hA : Disjoint (Z ∪ E) A) :
    0 ≤ Pinned.regionProfile (planeLaw ν) Z A - Pinned.regionProfile (planeLaw ν) (Z ∪ E) A := by
  apply ge_of_tendsto ((tendsto_planeProfile ν Z A).sub (tendsto_planeProfile ν (Z ∪ E) A))
  filter_upwards [tendsto_planeBox.eventually (eventually_ge_atTop Z),
    tendsto_planeBox.eventually (eventually_ge_atTop E),
    tendsto_planeBox.eventually (eventually_ge_atTop A)] with n hz he ha
  exact (Pinned.law (planeBoxLaw n) (planeBox n)).gain_nonneg hz
    (Finset.subset_sdiff.mpr ⟨he, hZE.symm⟩) (Finset.subset_sdiff.mpr ⟨ha, hA.symm⟩)

theorem planeProfile_drop_mono (hZE : Disjoint Z E) (hAB : A ⊆ B)
    (hB : Disjoint (Z ∪ E) B) :
    Pinned.regionProfile (planeLaw ν) Z A - Pinned.regionProfile (planeLaw ν) (Z ∪ E) A ≤
      Pinned.regionProfile (planeLaw ν) Z B - Pinned.regionProfile (planeLaw ν) (Z ∪ E) B := by
  apply le_of_tendsto_of_tendsto
    ((tendsto_planeProfile ν Z A).sub (tendsto_planeProfile ν (Z ∪ E) A))
    ((tendsto_planeProfile ν Z B).sub (tendsto_planeProfile ν (Z ∪ E) B))
  filter_upwards [tendsto_planeBox.eventually (eventually_ge_atTop Z),
    tendsto_planeBox.eventually (eventually_ge_atTop E),
    tendsto_planeBox.eventually (eventually_ge_atTop B)] with n hz he hb
  exact (Pinned.law (planeBoxLaw n) (planeBox n)).gain_mono hz
    (Finset.subset_sdiff.mpr ⟨he, hZE.symm⟩) hAB (Finset.subset_sdiff.mpr ⟨hb, hB.symm⟩)

/-- Deleting an observed strip changes the conditional information by at
most the gain from reading that strip against both endpoints together. -/
theorem planeProfile_abs_info_drop (hZE : Disjoint Z E) (hA : Disjoint (Z ∪ E) A)
    (hB : Disjoint (Z ∪ E) B) :
    |Partition.info (Pinned.regionProfile (planeLaw ν)) (Z ∪ E) A B -
      Partition.info (Pinned.regionProfile (planeLaw ν)) Z A B| ≤
      Pinned.regionProfile (planeLaw ν) Z (A ∪ B) -
        Pinned.regionProfile (planeLaw ν) (Z ∪ E) (A ∪ B) := by
  apply le_of_tendsto_of_tendsto
    ((tendsto_planeProfileInfo ν (Z ∪ E) A B).sub (tendsto_planeProfileInfo ν Z A B)).abs
    ((tendsto_planeProfile ν Z (A ∪ B)).sub (tendsto_planeProfile ν (Z ∪ E) (A ∪ B)))
  filter_upwards [tendsto_planeBox.eventually (eventually_ge_atTop Z),
    tendsto_planeBox.eventually (eventually_ge_atTop E),
    tendsto_planeBox.eventually (eventually_ge_atTop A),
    tendsto_planeBox.eventually (eventually_ge_atTop B)] with n hz he ha hb
  exact (Pinned.law (planeBoxLaw n) (planeBox n)).abs_info_drop hz
    (Finset.subset_sdiff.mpr ⟨he, hZE.symm⟩) (Finset.subset_sdiff.mpr ⟨ha, hA.symm⟩)
    (Finset.subset_sdiff.mpr ⟨hb, hB.symm⟩)

theorem planeProfile_abs_info_drop_le_of_gain (hZE : Disjoint Z E) (hA : Disjoint (Z ∪ E) A)
    (hB : Disjoint (Z ∪ E) B)
    (h : ∀ᶠ n in atTop, ∀ (hk : Z ⊆ planeBox n) (p : Pattern Z),
      Pinned.gain (planePinnedLaw hk p) (planeBox n \ Z) E (A ∪ B) ≤ D) :
    |Partition.info (Pinned.regionProfile (planeLaw ν)) (Z ∪ E) A B -
      Partition.info (Pinned.regionProfile (planeLaw ν)) Z A B| ≤ D :=
  (planeProfile_abs_info_drop ν hZE hA hB).trans
    (planeProfile_drop_le_of_gain ν hZE (Finset.disjoint_union_right.mpr ⟨hA, hB⟩) h)

end UniqueCFT
end
