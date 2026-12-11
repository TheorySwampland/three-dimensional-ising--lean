module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.ContinuumField

/-! The fourth cumulant of centered fields in the partition convention of the statement. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Finset MeasureTheory

/-- The four partitions of the insertion labels without singleton blocks. -/
private def fourthPartitions : Finset (Finset (Finset (Fin 4))) :=
  {{univ}, {{0, 1}, {2, 3}}, {{0, 2}, {1, 3}}, {{0, 3}, {1, 2}}}

private theorem fourthPartitions_valid :
    ∀ s ∈ fourthPartitions, s.SupIndep id ∧ s.sup id = univ ∧ ⊥ ∉ s := by
  intro s hs
  simp only [fourthPartitions, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact ⟨supIndep_singleton _ _, sup_singleton, by decide⟩
  all_goals exact ⟨(supIndep_pair (by decide)).mpr (by decide), by decide, by decide⟩

private theorem fourthPartitions_of_pair :
    ∀ A : Finset (Fin 4), A.card = 2 → {A, Aᶜ} ∈ fourthPartitions := by
  decide

/-- Each block uses at least two labels, leaving at most two blocks. In the
two-block case the complement of either block determines the other. -/
private theorem fourthPartitions_complete (π : Finpartition (univ : Finset (Fin 4)))
    (h : ∀ i : Fin 4, {i} ∉ π.parts) : π.parts ∈ fourthPartitions := by
  have hsize (A : Finset (Fin 4)) (hA : A ∈ π.parts) : 2 ≤ A.card := by
    have hpos := card_pos.mpr (π.nonempty_of_mem_parts hA)
    have hne : A.card ≠ 1 := by
      intro he
      obtain ⟨i, rfl⟩ := card_eq_one.mp he
      exact h i hA
    omega
  have hsum := π.sum_card_parts
  rw [card_univ, Fintype.card_fin] at hsum
  have hmin : π.parts.card * 2 ≤ 4 := by
    have hle := sum_le_sum hsize
    simpa only [sum_const, smul_eq_mul, hsum] using hle
  have hpos := card_pos.mpr (π.parts_nonempty univ_nonempty.ne_empty)
  have hsup := π.sup_parts
  rcases (show π.parts.card = 1 ∨ π.parts.card = 2 by omega) with hone | htwo
  · obtain ⟨A, hA⟩ := card_eq_one.mp hone
    rw [hA, sup_singleton, id_eq] at hsup
    rw [hA, hsup]
    exact mem_insert_self _ _
  · obtain ⟨A, B, hne, hab⟩ := card_eq_two.mp htwo
    have ha : A ∈ π.parts := hab ▸ mem_insert_self _ _
    have hb : B ∈ π.parts := hab ▸ mem_insert_of_mem (mem_singleton_self _)
    have hd : Disjoint A B := π.disjoint ha hb hne
    rw [hab, sup_insert, sup_singleton, id_eq, id_eq] at hsup
    have hc := (IsCompl.of_eq hd.eq_bot hsup).compl_eq
    rw [hab, sum_pair hne] at hsum
    rw [hab, ← hc]
    apply fourthPartitions_of_pair
    have hA := hsize A ha
    have hB := hsize B hb
    omega

/-- Sum over the sets of blocks, ignoring every partition with a singleton. -/
private theorem sum_fourthPartitions (F : Finset (Finset (Fin 4)) → ℝ)
    (hF : ∀ s, ∀ i : Fin 4, {i} ∈ s → F s = 0) :
    (∑ π : Finpartition (univ : Finset (Fin 4)), F π.parts) =
      F {univ} + (F {{0, 1}, {2, 3}} + (F {{0, 2}, {1, 3}} + F {{0, 3}, {1, 2}})) := by
  let S := (univ : Finset (Finpartition (univ : Finset (Fin 4)))).image Finpartition.parts
  have hS : fourthPartitions ⊆ S := by
    intro s hs
    obtain ⟨hi, hu, hn⟩ := fourthPartitions_valid s hs
    exact mem_image.mpr ⟨⟨s, hi, hu, hn⟩, mem_univ _, rfl⟩
  calc
    _ = ∑ s ∈ S, F s := (sum_image (fun _ _ _ _ he => Finpartition.ext he)).symm
    _ = ∑ s ∈ fourthPartitions, F s := by
      symm
      apply sum_subset hS
      intro s hs hn
      obtain ⟨π, _, rfl⟩ := mem_image.mp hs
      by_contra hne
      exact hn (fourthPartitions_complete π fun i hi => hne (hF _ i hi))
    _ = _ := by
      simp (disch := decide) only [fourthPartitions, sum_insert, sum_singleton]

/-- For a centered field the fourth connected moment is the joint moment minus
the three products of pair moments. The insertions need not be distinct. -/
theorem connectedMoment_four (μ : FieldLaw)
    (hμ : ∀ g : RealTest, (∫ ω : TemperedField, ω g ∂μ.toMeasure) = 0)
    (f : Fin 4 → RealTest) :
    connectedMoment μ f = mixedMoment μ f -
      mixedMoment μ ![f 0, f 1] * mixedMoment μ ![f 2, f 3] -
      mixedMoment μ ![f 0, f 2] * mixedMoment μ ![f 1, f 3] -
      mixedMoment μ ![f 0, f 3] * mixedMoment μ ![f 1, f 2] := by
  let F (s : Finset (Finset (Fin 4))) :=
    (-1 : ℝ) ^ (s.card - 1) * ((s.card - 1).factorial : ℝ) *
      ∏ b ∈ s, ∫ ω : TemperedField, ∏ i ∈ b, ω (f i) ∂μ.toMeasure
  have hF (s : Finset (Finset (Fin 4))) (i : Fin 4) (hi : {i} ∈ s) : F s = 0 := by
    unfold F
    exact mul_eq_zero_of_right _ (prod_eq_zero hi (by simp only [prod_singleton, hμ]))
  unfold connectedMoment
  rw [ite_eq_right (by decide), sum_fourthPartitions F hF]
  simp (disch := decide) only [F, card_singleton, card_pair, prod_singleton, prod_pair,
    mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
  ring

end ConstructiveQFT.Model.Ising3D.ScalingLimit
