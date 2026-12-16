module

public import UniqueCFT.Entropy.Contact.SeamCover
public import UniqueCFT.Entropy.Contact.SeamRecovery
public import UniqueCFT.Lattice.Planar.Records
public import UniqueCFT.Lattice.Planar.Union

/-! A variable insensitive to each of finitely many separated updates
is insensitive to all of them jointly. The comparison uses the same
reference densities as the corresponding plane operators. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open QFTModel.Ising3D MeasureTheory Filter Set Coupling

variable {μ : FieldLaw} (D : Records μ) (hs : D.system.Split)
    {i j : Patch} {f : TemperedField → ℝ}

include hs

/-- An update of i cannot read the core of j from its reference ring. -/
theorem ignore_pair (hd : Disjoint i.window j.core) (hf : Integrable f μ.toMeasure)
    (hi : AEStronglyMeasurable[localGerm i.coreᶜ] f μ.toMeasure)
    (hj : AEStronglyMeasurable[localGerm j.coreᶜ] f μ.toMeasure) :
    AEStronglyMeasurable[localGerm (i.core ∪ j.core)ᶜ] f μ.toMeasure := by
  have hh : i.ring ⊆ (i.core ∪ j.core)ᶜ := by
    intro x hx ha
    exact ha.elim hx.2 (disjoint_left.mp hd hx.1)
  have hgap : (i.core ∪ j.core) \ j.core ⊆ i.window := by
    rintro x ⟨hx, hn⟩
    exact i.inside (hx.resolve_right hn)
  have hjoin : JointEvents μ.toMeasure (localGerm j.coreᶜ)
      (localGerm (i.core ∪ j.core)ᶜ) (localGerm i.window) :=
    (hs.outside (i.union j) j subset_union_right).mono le_rfl (localGerm_mono hgap)
  obtain ⟨K, hK, hk⟩ := D.bound i
  exact (D.reference i).intersect_real (localGerm_le _) (localGerm_le _) (localGerm_le _)
    (localGerm_mono hh) (localGerm_mono (compl_subset_compl.mpr subset_union_left))
    (localGerm_mono (compl_subset_compl.mpr subset_union_right)) hjoin
    ((D.correction i).record.mono (localGerm_le _))
    ⟨_, one_div_pos.mpr hK, hk.mono fun _ hx => hx.1⟩ hf hi hj

variable {β : Type*} {P : β → Patch} {s : Finset β}

theorem ignore_finite (hne : s.Nonempty)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (P i).window (P j).core)
    (hf : Integrable f μ.toMeasure)
    (hi : ∀ i ∈ s, AEStronglyMeasurable[localGerm (P i).coreᶜ] f μ.toMeasure) :
    ∃ b : Patch, b.core = ⋃ i ∈ s, (P i).core ∧
      AEStronglyMeasurable[localGerm b.coreᶜ] f μ.toMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert i s his ih =>
    have h₁ := hi i (Finset.mem_insert_self _ _)
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · exact ⟨P i, by simp, h₁⟩
    obtain ⟨b, hb, hx⟩ := ih hs'
      (fun j hj k hk => hd j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
      (fun j hj => hi j (Finset.mem_insert_of_mem hj))
    have he : Disjoint (P i).window b.core := by
      rw [hb]
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨j, hj, hm⟩ := mem_iUnion₂.mp hy
      have hne' : i ≠ j := fun h => his (h ▸ hj)
      exact disjoint_left.mp (hd i (Finset.mem_insert_self _ _) j
        (Finset.mem_insert_of_mem hj) hne') hx hm
    exact ⟨(P i).union b, by change (P i).core ∪ b.core = _; simp [hb],
      D.ignore_pair hs he hf h₁ hx⟩

/-- The corrected prediction on the bounded reference window may then
discard all the selected cores. This includes the empty cut. -/
theorem ignore_in_window (i : Patch)
    (hc : ∀ j ∈ s, (P j).core ⊆ i.core)
    (hd : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → Disjoint (P j).window (P k).core)
    (hf : Integrable f μ.toMeasure)
    (hi : ∀ j ∈ s, AEStronglyMeasurable[localGerm (P j).coreᶜ] f μ.toMeasure) :
    AEStronglyMeasurable[localGerm (i.window \ ⋃ j ∈ s, (P j).core)]
      (μ.toMeasure[f * D.q i | localGerm i.window]) μ.toMeasure := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [show (⋃ j ∈ (∅ : Finset β), (P j).core) = (∅ : Set ℂ) by simp, sdiff_empty]
    exact stronglyMeasurable_condExp.aestronglyMeasurable
  obtain ⟨b, hb, hx⟩ := D.ignore_finite hs hne hd hf hi
  have hsub : b.core ⊆ i.core := by rw [hb]; exact iUnion₂_subset hc
  have hjoin : JointEvents μ.toMeasure (localGerm b.coreᶜ) (localGerm i.coreᶜ)
      (localGerm (i.window \ b.core)) :=
    (hs.outside i b hsub).mono le_rfl (localGerm_mono (sdiff_subset_sdiff i.inside Subset.rfl))
  rw [← hb]
  exact (D.reference i).project hjoin (localGerm_le _) (localGerm_le _)
    (localGerm_mono (compl_subset_compl.mpr hsub)) (localGerm_mono (fun _ hh => hh.2))
    (localGerm_mono sdiff_subset) (localGerm_mono (sdiff_subset_sdiff Subset.rfl hsub))
    ((D.correction i).record.mono (localGerm_le _)) hf hx

end UniqueCFT.Entropy.Planar.Records
end
