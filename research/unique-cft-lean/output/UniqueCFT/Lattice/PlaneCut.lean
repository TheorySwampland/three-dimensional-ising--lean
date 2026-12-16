module

public import UniqueCFT.Lattice.Record.Band
public import UniqueCFT.Lattice.PlaneMixedLoss

/-! A common measured set split between two retained sides and a narrow
discarded band. The band may have a disconnected rectifiable cover. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Record

open Entropy Filter
open QFTModel.Ising3D (CriticalState)

/-- Geometry and disjointness used in the removal of a classical band. -/
structure RecordCut (Γ : Set ℂ) (D δ a : ℝ) (ω : Circle × ℂ)
    (W A B L R E : Finset PlaneSite) : Prop where
  union : L ∪ R ∪ E = W
  split : Disjoint (L ∪ R) E
  left : Disjoint W A
  right : Disjoint W B
  ends : Disjoint A B
  band : ∀ i ∈ E, a • Sweep.position ω i ∈ Metric.thickening δ Γ
  far : ∀ j ∈ A ∪ B, ∀ z ∈ Γ, D ≤ dist (a • Sweep.position ω j) z

variable {Γ : Set ℂ} {D δ a η C β : ℝ} {ω : Circle × ℂ}
    {W A B L R E : Finset PlaneSite}

theorem BandGain.abs_gain_drop (h : BandGain Γ D η C β) (ν : CriticalState)
    (hc : RecordCut Γ D δ a ω W A B L R E) (ha : 0 < a) (hδ : 0 ≤ δ) (hs : δ + a ≤ η) :
    |(Pinned.regionProfile (planeLaw ν) W A - Pinned.regionProfile (planeLaw ν) (W ∪ B) A) -
      (Pinned.regionProfile (planeLaw ν) (L ∪ R) A -
        Pinned.regionProfile (planeLaw ν) (L ∪ R ∪ B) A)| ≤ C * (δ + a) ^ β := by
  rw [← hc.union]
  apply planeProfile_abs_gain_drop_le_of_gain ν hc.split (hc.union.symm ▸ hc.left)
    (hc.union.symm ▸ hc.right) hc.ends
  exact Eventually.of_forall fun _ _ hk p he hu => h hk p he hu ha hδ hs hc.band
    (fun j hj => hc.far j (Finset.mem_union_left _ hj))

theorem BandGain.abs_info_drop (h : BandGain Γ D η C β) (ν : CriticalState)
    (hc : RecordCut Γ D δ a ω W A B L R E) (ha : 0 < a) (hδ : 0 ≤ δ) (hs : δ + a ≤ η) :
    |Partition.info (Pinned.regionProfile (planeLaw ν)) W A B -
      Partition.info (Pinned.regionProfile (planeLaw ν)) (L ∪ R) A B| ≤ C * (δ + a) ^ β := by
  rw [← hc.union]
  exact h.loss ν hc.split (hc.union.symm ▸ hc.left) (hc.union.symm ▸ hc.right)
    ha hδ hs hc.band hc.far

end UniqueCFT.Record
end
