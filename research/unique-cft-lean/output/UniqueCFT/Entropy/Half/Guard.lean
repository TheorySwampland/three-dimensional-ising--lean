module

public import UniqueCFT.Entropy.Partition.Record
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reading a whole wing a disk at a time. All the external collars
are measured before the disks themselves. Overlaps between disks,
and between their collars, are allowed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Half

open Finset Partition

variable {ι : Type*} [DecidableEq ι]

/-- Uniform information charge under arbitrary previous measurements,
for a disk and the full exterior of its doubled disk. -/
def DiskBudget (U : Finset ι) (S : Finset ι → Finset ι → ℝ) (p : ι → ℂ) (e d : ℝ) : Prop :=
  ∀ (c : ℂ) (r : ℝ), d ≤ r → ∀ P Q, P ⊆ U → Q ⊆ U →
    (∀ i ∈ P, ‖p i - c‖ ≤ r) → (∀ i ∈ Q, 2 * r ≤ ‖p i - c‖) → Budget U S P Q e

abbrev Disk := ℂ × ℝ

def inside (p : ι → ℂ) (A : Finset ι) (z : Disk) :=
  A.filter fun i => ‖p i - z.1‖ ≤ z.2

def guard (p : ι → ℂ) (U A : Finset ι) (z : Disk) :=
  (U \ A).filter fun i => ‖p i - z.1‖ ≤ 2 * z.2

def records (p : ι → ℂ) (U A : Finset ι) (J : Finset Disk) :=
  J.biUnion (guard p U A) ∪ J.biUnion (inside p A)

variable {U A B : Finset ι} {S : Finset ι → Finset ι → ℝ} {p : ι → ℂ}
    {J : Finset Disk} {e d : ℝ}

theorem records_sub (hA : A ⊆ U) : records p U A J ⊆ U := by
  apply union_subset
  · exact biUnion_subset.mpr fun _ _ => (filter_subset _ _).trans sdiff_subset
  · exact biUnion_subset.mpr fun _ _ => (filter_subset _ _).trans hA

theorem recorded {i : ι} (hi : i ∈ A) {z : Disk} (hz : z ∈ J)
    (hx : ‖p i - z.1‖ ≤ z.2) : i ∈ records p U A J :=
  mem_union_right _ (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hi,hx⟩⟩)

theorem DiskBudget.read (h : DiskBudget U S p e d) (hL : Law U S) (hd : 0 ≤ d)
    (hA : A ⊆ U) (hB : B ⊆ U) (hab : Disjoint A B)
    (hj : ∀ z ∈ J, d ≤ z.2) (hq : ∀ z ∈ J, ∀ i ∈ B, 4 * z.2 ≤ ‖p i - z.1‖) :
    info S ∅ A B ≤ remaining S A B (records p U A J) + (J.card : ℝ) * (3 * e) := by
  have hg (z : Disk) (_ : z ∈ J) : guard p U A z ⊆ U :=
    (filter_subset _ _).trans sdiff_subset
  have he (z : Disk) (_ : z ∈ J) : inside p A z ⊆ A := filter_subset _ _
  have hs (z : Disk) (hz : z ∈ J) : Budget U S (guard p U A z) B e := by
    refine h z.1 (2 * z.2) (by linarith only [hd, hj z hz]) _ _ (hg z hz) hB
      (fun _ hi => (mem_filter.mp hi).2) (fun i hi => ?_)
    linarith only [hq z hz i hi]
  have ht (z : Disk) (hz : z ∈ J) : Budget U S (inside p A z) (U \ (guard p U A z ∪ A)) e := by
    refine h z.1 z.2 (hj z hz) _ _ ((he z hz).trans hA) sdiff_subset
      (fun _ hi => (mem_filter.mp hi).2) (fun i hi => ?_)
    obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
    have ha : i ∉ A := fun ha => hn (mem_union_right _ ha)
    by_contra! ht
    exact hn (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,ha⟩,ht.le⟩))
  have ha := hL.guards (empty_subset _) hA hB J (guard p U A) hg
    (fun _ _ => disjoint_sdiff_self_left.mono_left (filter_subset _ _)) hs
  have hb := hL.cuts (biUnion_subset.mpr hg) hA hB hab J (inside p A) he
    (fun _ hz => subset_biUnion_of_mem (guard p U A) hz) ht
  rw [empty_union] at ha
  apply le_trans (show info S ∅ A B ≤ _ by simpa only [remaining,sdiff_empty] using ha)
  exact (add_le_add_left hb _).trans_eq (by unfold records; ring)

end UniqueCFT.Entropy.Half
end
