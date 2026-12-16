module

public import UniqueCFT.Lattice.PlanePinConvergence
public import UniqueCFT.Entropy.Mutual.Compact
public import UniqueCFT.Entropy.Mutual.Exterior
public import UniqueCFT.Entropy.Pinned.Bound

/-! Transfer finite-box product estimates, allowing a different pair of
reference states for every pin pattern and every box. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Mutual Filter
open QFTModel.Ising3D (CriticalState)
open scoped Topology Matrix.Norms.L2Operator

variable (ν : CriticalState) {Z A B : Finset PlaneSite} {C δ : ℝ}

theorem planePinnedJoint_productBound (p : Pattern Z) (hz : Disjoint Z (A ∪ B))
    (hd : Disjoint A B) (h : ∀ᶠ n in atTop, ∀ hk : Z ⊆ planeBox n,
      ProductBound (finiteJoint (planePinnedLaw hk p) (planeBox n \ Z) hd) C) :
    ProductBound (localJoint (PinnedLaw (planeLaw ν) p) hd) C := by
  apply ProductBound.of_tendsto (tendsto_planePinnedJoint ν p hz hd) tendsto_const_nhds
  filter_upwards [h, tendsto_planeBox.eventually (eventually_ge_atTop Z)] with n hn hk
  rw [← planePinnedLaw_eq hk]
  exact hn hk

theorem planeProfileInfo_le_log (hz : Disjoint Z (A ∪ B)) (hd : Disjoint A B)
    (h : ∀ᶠ n in atTop, ∀ (hk : Z ⊆ planeBox n) (p : Pattern Z),
      ProductBound (finiteJoint (planePinnedLaw hk p) (planeBox n \ Z) hd) C) :
    Partition.info (Pinned.regionProfile (planeLaw ν)) Z A B ≤ Real.log C := by
  apply le_of_tendsto (tendsto_planeProfileInfo ν Z A B)
  filter_upwards [h, tendsto_planeBox.eventually (eventually_ge_atTop Z),
    tendsto_planeBox.eventually (eventually_ge_atTop (A ∪ B))] with n hn hk hab
  have hi := Finset.subset_sdiff.mpr ⟨hab, hz.symm⟩
  refine Pinned.info_le_log _ (Finset.subset_union_left.trans hi)
    (Finset.subset_union_right.trans hi) hd (fun p _ => ?_)
  rw [← planePinnedLaw_eq hk]
  exact hn hk p

theorem planeProfileInfo_le_of_close (hz : Disjoint Z (A ∪ B)) (hd : Disjoint A B)
    (hδ : 0 ≤ δ) (h : ∀ᶠ n in atTop, ∀ (hk : Z ⊆ planeBox n) (p : Pattern Z),
      let ρ := finiteJoint (planePinnedLaw hk p) (planeBox n \ Z) hd
      ProductBound ρ C ∧ ∀ X, |((ρ - product ρ) * X).trace| ≤ δ * ‖X‖) :
    Partition.info (Pinned.regionProfile (planeLaw ν)) Z A B ≤
      (5 + 2 * Real.sqrt C + C / 4) * δ ^ (1 / 4 : ℝ) := by
  apply le_of_tendsto (tendsto_planeProfileInfo ν Z A B)
  filter_upwards [h, tendsto_planeBox.eventually (eventually_ge_atTop Z),
    tendsto_planeBox.eventually (eventually_ge_atTop (A ∪ B))] with n hn hk hab
  have hi := Finset.subset_sdiff.mpr ⟨hab, hz.symm⟩
  refine Pinned.info_le_of_close _ (Finset.subset_union_left.trans hi)
    (Finset.subset_union_right.trans hi) hd (fun p _ => ?_) hδ (fun p _ => ?_)
  · rw [← planePinnedLaw_eq hk]
    exact (hn hk p).1
  · rw [← planePinnedLaw_eq hk]
    exact (hn hk p).2

theorem planeProfileExterior_le_log (hab : A ⊆ B) (hz : Disjoint Z B)
    (h : ∀ᶠ n in atTop, ∀ (hk : Z ⊆ planeBox n) (p : Pattern Z),
      ProductBound (exteriorJoint (planePinnedLaw hk p) (planeBox n \ Z) hab) C) :
    Pinned.regionProfile (planeLaw ν) Z A + Pinned.regionProfile (planeLaw ν) Z B -
      Pinned.regionProfile (planeLaw ν) Z (B \ A) ≤ Real.log C := by
  apply le_of_tendsto (tendsto_planeProfileExterior ν hab hz)
  filter_upwards [h, tendsto_planeBox.eventually (eventually_ge_atTop Z),
    tendsto_planeBox.eventually (eventually_ge_atTop B)] with n hn hk hb
  have hi := Finset.subset_sdiff.mpr ⟨hb, hz.symm⟩
  refine Pinned.info_le_of_branches _ (hab.trans hi) Finset.sdiff_subset (fun p _ => ?_)
  rw [← planePinnedLaw_eq hk]
  exact cmi_exterior_le_log _ _ hab hi (hn hk p)

end UniqueCFT
end
