module

public import UniqueCFT.Entropy.Half.Guard
import Mathlib.Tactic.Linarith

/-! Any incoming record is allowed before reading a covering family of
disks. First read their exterior guards, then read their interiors. At
the last stage nothing remains of the first wing. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Half

open Finset Partition

variable {ι : Type*} [DecidableEq ι]
    {U A B : Finset ι} {S : Finset ι → Finset ι → ℝ} {p : ι → ℂ}
    {J : Finset Disk} {e d : ℝ}

theorem DiskBudget.cover (h : DiskBudget U S p e d) (hL : Law U S) (hd : 0 ≤ d)
    (hA : A ⊆ U) (hB : B ⊆ U) (hab : Disjoint A B)
    (hj : ∀ z ∈ J, d ≤ z.2) (hq : ∀ z ∈ J, ∀ i ∈ B, 4 * z.2 ≤ ‖p i - z.1‖)
    (hc : ∀ i ∈ A, ∃ z ∈ J, ‖p i - z.1‖ ≤ z.2) :
    Budget U S A B (J.card * (3 * e)) := by
  have hg (z : Disk) (_ : z ∈ J) : guard p U A z ⊆ U :=
    (filter_subset _ _).trans sdiff_subset
  have he (z : Disk) (_ : z ∈ J) : inside p A z ⊆ A := filter_subset _ _
  have hs (z : Disk) (hz : z ∈ J) : Budget U S (guard p U A z) B e := by
    refine h z.1 (2 * z.2) (by linarith only [hd,hj z hz]) _ _ (hg z hz) hB
      (fun _ hi => (mem_filter.mp hi).2) (fun i hi => ?_)
    linarith only [hq z hz i hi]
  have ht (z : Disk) (hz : z ∈ J) : Budget U S (inside p A z) (U \ (guard p U A z ∪ A)) e := by
    refine h z.1 z.2 (hj z hz) _ _ ((he z hz).trans hA) sdiff_subset
      (fun _ hi => (mem_filter.mp hi).2) (fun i hi => ?_)
    obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
    have ha : i ∉ A := fun ha => hn (mem_union_right _ ha)
    exact le_of_not_gt fun hu =>
      hn (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,ha⟩,hu.le⟩))
  refine ⟨hab, fun Z hZ => ?_⟩
  have ha := hL.guards hZ hA hB J (guard p U A) hg
    (fun _ _ => disjoint_sdiff_self_left.mono_left (filter_subset _ _)) hs
  have hb := hL.cuts (union_subset hZ (biUnion_subset.mpr hg)) hA hB hab J (inside p A) he
    (fun _ hz => (subset_biUnion_of_mem (guard p U A) hz).trans subset_union_right) ht
  have hall : A ⊆ J.biUnion (inside p A) := by
    intro i hi
    obtain ⟨z,hz,hi'⟩ := hc i hi
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hi,hi'⟩⟩
  have hz : A \ (Z ∪ J.biUnion (guard p U A) ∪ J.biUnion (inside p A)) = ∅ :=
    sdiff_eq_empty_iff_subset.mpr (hall.trans subset_union_right)
  unfold remaining at hb
  rw [hz] at hb
  have hzinfo (T W : Finset ι) : info S W ∅ T = 0 := by simp [info,cmi]
  rw [hzinfo,zero_add] at hb
  unfold remaining at ha
  linarith only [ha,hb]

end UniqueCFT.Entropy.Half
end
