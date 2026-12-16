module

public import UniqueCFT.Entropy.Roll.Guard

/-! With the two guards in place, the remaining remote information
can be charged to a single pair of separated regions. -/

@[expose] public section
namespace UniqueCFT.Entropy.Sweep.Roll.Guard

open UniqueCFT.Entropy.Sweep.Inner Finset

variable {ι : Type*} [DecidableEq ι] {S : Finset ι → ℝ}
    {B C X G F K T U V D : Finset ι} {f : ι → ℝ} {H : ι → Finset ι} {i : ι}

theorem extend_history (h : Submodular S) (hab : B ⊆ D) (hd : D ⊆ B ∪ V) (hi : i ∉ D) :
    siteGain S V D i ≤ siteGain S V B i := by
  have he : D ∪ V = B ∪ V :=
    Subset.antisymm (union_subset hd subset_union_right)
      (union_subset_union hab (Subset.refl _))
  rw [siteGain_eq, siteGain_eq, he]
  exact sub_le_sub (h.increment_antitone hab hi) le_rfl

theorem portion (h : Submodular S) (hu : U ⊆ C) (hc : C ⊆ X ∪ U ∪ V)
    (ho : Set.InjOn f C) (he : ∀ i ∈ C, H i = B ∪ earlier f C i)
    (ht : T ⊆ U) (hd : Disjoint U V) (hx : Disjoint T X) (hb : Disjoint T B) :
    (∑ i ∈ T, siteGain S (X ∪ V) (H i) i) ≤
      (∑ i ∈ T, siteGain S X (H i) i) + cmi S V (B ∪ X) U := by
  have hp (i : ι) (hi : i ∈ T) :
      siteGain S (X ∪ V) (H i) i ≤ siteGain S X (H i) i +
        siteGain S V ((B ∪ X) ∪ earlier f U i) i := by
    rw [siteGain, cmi_chain]
    apply add_le_add le_rfl
    change siteGain S V (H i ∪ X) i ≤ _
    rw [he _ (hu (ht hi)), union_right_comm]
    apply extend_history h
    · apply union_subset_union (Subset.refl _)
      intro j hj
      obtain ⟨hj, hf⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hu hj,hf⟩
    · intro j hj
      rcases mem_union.mp hj with hj | hj
      · exact mem_union_left _ (mem_union_left _ hj)
      obtain ⟨hj, hf⟩ := mem_filter.mp hj
      rcases mem_union.mp (hc hj) with hx | hv
      · rcases mem_union.mp hx with hx | hu'
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hx))
        exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hu',hf⟩))
      exact mem_union_right _ hv
    · simp only [earlier, mem_union, mem_filter, lt_self_iff_false, and_false, or_false, not_or]
      exact ⟨disjoint_left.mp hb hi, disjoint_left.mp hx hi⟩
  apply (sum_le_sum hp).trans
  rw [sum_add_distrib, ← ordered_sum S V (B ∪ X) (ho.mono hu)]
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg ht
    (fun _ hi _ => siteGain_nonneg h (disjoint_left.mp hd hi)))

/-- The full two-guard estimate with arbitrary observation order.
A different part of the remote set may be visible from each root. -/
theorem remote (h : Submodular S) (hx : X ⊆ C) (hg : G ⊆ C) (hd : Disjoint X G)
    (hf : F ⊆ C) (hk : K ⊆ C) (hc : C ⊆ F ∪ K) (hfx : Disjoint F X) (hkg : Disjoint K G)
    (ht : T ⊆ F ∩ K) (ho : Set.InjOn f C) (he : ∀ i ∈ C, H i = B ∪ earlier f C i)
    (hu : U ⊆ C) (hall : C ⊆ X ∪ G ∪ U ∪ V) (htu : T ⊆ U)
    (huv : Disjoint U V) (hb : Disjoint T B) (W : ι → Finset ι)
    (hw : ∀ i ∈ T, W i ⊆ X ∪ G ∪ V) :
    (∑ i ∈ T, siteGain S (W i) (H i) i) ≤
      (∑ i ∈ F, siteGain S X (H i) i) + (∑ i ∈ K, siteGain S G (H i) i) +
        cmi S V (B ∪ (X ∪ G)) U := by
  have htg : Disjoint T (X ∪ G) :=
    disjoint_union_right.mpr ⟨hfx.mono_left (ht.trans inter_subset_left),
      hkg.mono_left (ht.trans inter_subset_right)⟩
  have ht' : Disjoint T (X ∪ G ∪ V) := disjoint_union_right.mpr ⟨htg, huv.mono_left htu⟩
  refine le_trans ?_ ((portion h hu hall ho he htu huv htg hb).trans
    (add_le_add (two h hx hg hd hf hk hc hfx hkg ht ho he) le_rfl))
  exact sum_le_sum fun i hi => siteGain_le h (hw i hi) (disjoint_left.mp ht' hi)

end UniqueCFT.Entropy.Sweep.Roll.Guard
