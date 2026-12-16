module

public import UniqueCFT.Entropy.Inner.Ordered

/-! Two separated guards in one ordered sweep. The entropy increments
at their own sites can have either sign. They cancel before any
nonnegative estimates are applied. -/

@[expose] public section
namespace UniqueCFT.Entropy.Sweep.Roll.Guard

open UniqueCFT.Entropy.Sweep.Inner Finset

variable {ι : Type*} [DecidableEq ι] {S : Finset ι → ℝ} {B C X G F K T : Finset ι}
    {f : ι → ℝ} {H : ι → Finset ι} {i : ι}

/-- Reading two disjoint portions first costs at most the sum of the
two individual readings. Both portions belong to the swept region. -/
theorem union_le (h : Submodular S) (hx : X ⊆ C) (hg : G ⊆ C) (hd : Disjoint X G) :
    cmi S (X ∪ G) B C ≤ cmi S X B C + cmi S G B C := by
  have e (Y : Finset ι) (hy : Y ⊆ C) :
      cmi S Y B C = S (B ∪ Y) - S B := by
    rw [cmi, union_assoc, union_eq_right.mpr (hy.trans subset_union_right), union_comm Y B]
    ring
  have hp := h.cmi_nonneg_of_disjoint (B := B) hd
  rw [e _ (union_subset hx hg), e _ hx, e _ hg]
  rw [cmi, union_comm X B, union_assoc] at hp
  linarith only [hp]

/-- If a root belongs to the older guard, adding a different guard
still has zero increment there. Otherwise ordinary monotonicity applies. -/
theorem compare (h : Submodular S) (hi : i ∉ X) :
    siteGain S G B i ≤ siteGain S (X ∪ G) B i := by
  by_cases hg : i ∈ G
  · have hu : i ∈ B ∪ (X ∪ G) := mem_union_right _ (mem_union_right _ hg)
    simp only [siteGain_eq, increment, insert_eq_of_mem (mem_union_right B hg),
      insert_eq_of_mem hu, sub_self, sub_zero, le_refl]
  exact siteGain_le h subset_union_right (by simp [hi,hg])

theorem debit (h : Submodular S) (hx : Disjoint F X) (hg : Disjoint K G)
    (ht : T ⊆ F ∩ K) (hi : i ∈ F ∪ K) :
    siteGain S X B i + siteGain S G B i - siteGain S (X ∪ G) B i +
        (if i ∈ T then siteGain S (X ∪ G) B i else 0) ≤
      (if i ∈ F then siteGain S X B i else 0) +
      (if i ∈ K then siteGain S G B i else 0) := by
  by_cases hit : i ∈ T
  · obtain ⟨hf,hk⟩ := mem_inter.mp (ht hit)
    rw [ite_eq_left hit, ite_eq_left hf, ite_eq_left hk, sub_add_cancel]
  rw [ite_eq_right hit, add_zero]
  by_cases hf : i ∈ F
  · have hin := disjoint_left.mp hx hf
    rw [ite_eq_left hf]
    by_cases hk : i ∈ K
    · rw [ite_eq_left hk]
      exact sub_le_self _ (siteGain_nonneg h
        (fun hh => (mem_union.mp hh).elim hin (disjoint_left.mp hg hk)))
    rw [ite_eq_right hk, add_zero, add_sub_assoc]
    exact add_le_of_nonpos_right (sub_nonpos.mpr (compare h hin))
  have hk := (mem_union.mp hi).resolve_left hf
  have he := compare (S := S) (B := B) (G := X) h (disjoint_left.mp hg hk)
  rw [union_comm G X] at he
  rw [ite_eq_right hf, ite_eq_left hk, zero_add, add_comm, add_sub_assoc]
  exact add_le_of_nonpos_right (sub_nonpos.mpr he)

private theorem sum_ite {U C : Finset ι} (hu : U ⊆ C) (q : ι → ℝ) :
    (∑ i ∈ C, if i ∈ U then q i else 0) = ∑ i ∈ U, q i := by
  rw [← sum_filter]
  exact sum_congr (by ext; simp only [mem_filter]; exact and_iff_right_of_imp (@hu _)) (fun _ _ => rfl)

/-- Cancel the near parts at both ends before charging the far tests.
The two paying sets may overlap and need not form a partition. -/
theorem two (h : Submodular S) (hx : X ⊆ C) (hg : G ⊆ C) (hd : Disjoint X G)
    (hf : F ⊆ C) (hk : K ⊆ C) (hc : C ⊆ F ∪ K) (hfx : Disjoint F X) (hkg : Disjoint K G)
    (ht : T ⊆ F ∩ K) (ho : Set.InjOn f C)
    (he : ∀ i ∈ C, H i = B ∪ earlier f C i) :
    (∑ i ∈ T, siteGain S (X ∪ G) (H i) i) ≤
      (∑ i ∈ F, siteGain S X (H i) i) + ∑ i ∈ K, siteGain S G (H i) i := by
  have hp := sum_le_sum (s := C) fun i hi => debit (B := H i) h hfx hkg ht (hc hi)
  have ht' := (ht.trans inter_subset_left).trans hf
  rw [sum_add_distrib, sum_ite ht', sum_sub_distrib, sum_add_distrib,
    sum_add_distrib, sum_ite hf, sum_ite hk, ordered_history S X B ho he,
    ordered_history S G B ho he, ordered_history S (X ∪ G) B ho he] at hp
  exact le_trans (le_add_of_nonneg_left (sub_nonneg.mpr (union_le h hx hg hd))) hp

end UniqueCFT.Entropy.Sweep.Roll.Guard
