module

public import UniqueCFT.Entropy.SweepOrder
public import UniqueCFT.Entropy.SubmodularInfo
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite four-entropy inequality for two increasing regions.
Only entries into their intersection need to be ordered. All changes
of the two wings at fixed intersection increase the information. -/

@[expose] public section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open Finset

variable {ι : Type*} [DecidableEq ι] {S : Finset ι → ℝ}
    {P R P' R' A B : Finset ι} {clock : ι → ℝ} {U V : ι → Finset ι}

def gap (S : Finset ι → ℝ) (P R : Finset ι) :=
  S P + S R - S (P ∩ R) - S (P ∪ R)

def entry (S : Finset ι → ℝ) (i : ι) (P R : Finset ι) :=
  increment S i P + increment S i R - increment S i (P ∩ R) - increment S i (P ∪ R)

theorem gap_nonneg (h : Submodular S) (P R : Finset ι) : 0 ≤ gap S P R := by
  unfold gap
  linarith only [h P R]

theorem gap_cmi (S : Finset ι → ℝ) (P R : Finset ι) :
    gap S P R = cmi S P (P ∩ R) R := by
  rw [cmi, union_eq_left.mpr inter_subset_left, union_eq_right.mpr inter_subset_right, gap]

theorem gap_mono (h : Submodular S) (hP : P ⊆ P') (hR : R ⊆ R')
    (he : P ∩ R = P' ∩ R') : gap S P R ≤ gap S P' R' := by
  rw [gap_cmi, gap_cmi, he]
  exact (h.cmi_mono_left hP (inter_subset_inter (Subset.refl _) hR)).trans
    (h.cmi_mono_right hR (Subset.refl _))

theorem entry_gap (S : Finset ι → ℝ) (i : ι) (P R : Finset ι) :
    entry S i P R = gap S (insert i P) (insert i R) - gap S P R := by
  have h₁ : insert i P ∩ insert i R = insert i (P ∩ R) := by
    ext
    simp only [mem_insert,mem_inter]
    tauto
  have h₂ : insert i P ∪ insert i R = insert i (P ∪ R) := by
    ext
    simp only [mem_insert,mem_union]
    tauto
  rw [gap, gap, h₁, h₂, entry]
  simp only [increment]
  ring

/-- The bound includes all signed changes at disk entrances.
The two wings may start at any nonnegative initial information. -/
theorem entry_sum_le (h : Submodular S) (hi : Set.InjOn clock A)
    (hend : P ∩ R = B ∪ A)
    (hup : ∀ i ∈ A, B ∪ earlier clock A i = U i ∩ V i)
    (hstep : ∀ i ∈ A, U i ⊆ P ∧ V i ⊆ R)
    (hmove : ∀ i ∈ A, ∀ j ∈ A, clock i < clock j → U i ⊆ U j ∧ V i ⊆ V j) :
    (∑ i ∈ A, entry S i (U i) (V i)) ≤ gap S P R := by
  induction A using Finset.strongInductionOn generalizing P R with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|hA
    · rw [sum_empty]
      exact gap_nonneg h _ _
    obtain ⟨j,hj,hmax⟩ := A.exists_max_image clock hA
    have hj' : earlier clock A j = A.erase j := by
      ext i
      rw [earlier,mem_filter,mem_erase]
      exact ⟨fun h' => ⟨ne_of_apply_ne clock h'.2.ne,h'.1⟩,
        fun h' => ⟨h'.2,(hmax i h'.2).lt_of_ne (fun e => h'.1 (hi h'.2 hj e))⟩⟩
    have he : U j ∩ V j = B ∪ A.erase j := by rw [← hup j hj, hj']
    have hu (i) (hit : i ∈ A.erase j) :
        B ∪ earlier clock (A.erase j) i = U i ∩ V i := by
      have hh : earlier clock (A.erase j) i = earlier clock A i := by
        ext k
        rw [earlier,earlier,mem_filter,mem_filter,mem_erase]
        exact ⟨fun h' => ⟨h'.1.2,h'.2⟩,fun h' =>
          ⟨⟨ne_of_apply_ne clock (h'.2.trans_le (hmax i (mem_erase.mp hit).2)).ne,h'.1⟩,h'.2⟩⟩
      rw [hh,hup i (mem_erase.mp hit).2]
    have hs := erase_subset j A
    have hh (i) (hit : i ∈ A.erase j) := hmove i (hs hit) j hj
      (mem_filter.mp (show i ∈ earlier clock A j by rwa [hj'])).2
    have hp := ih _ (erase_ssubset hj) (hi.mono hs) he hu hh
      (fun i hi' k hk => hmove i (hs hi') k (hs hk))
    have hj₁ := (show j ∈ P ∩ R by rw [hend]; exact mem_union_right _ hj)
    have hj₂ : insert j (U j) ∩ insert j (V j) = P ∩ R := by
      rw [hend]
      have hh' : insert j (U j) ∩ insert j (V j) = insert j (U j ∩ V j) := by
        ext
        simp only [mem_inter, mem_insert]
        tauto
      rw [hh',he,← union_insert,insert_erase hj]
    have hb := gap_mono h (insert_subset (mem_inter.mp hj₁).1 (hstep j hj).1)
      (insert_subset (mem_inter.mp hj₁).2 (hstep j hj).2) hj₂
    rw [← sum_erase_add _ _ hj, entry_gap]
    linarith only [hb,hp]

end UniqueCFT.Entropy.Sweep.Inner.Far
