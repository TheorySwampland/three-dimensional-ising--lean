module

public import UniqueCFT.Entropy.SweepExterior
public import UniqueCFT.Entropy.SweepMean
import Mathlib.Tactic.Linarith

/-! Changes of a bounded column. The ordinary mutual information
increases under enlargement of either window and is unchanged by
a common translation of both windows. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Column

open MeasureTheory Set

variable {S : Finset Site → ℝ} {A B P Q : Set ℂ}

theorem mutual_nonneg (hs : Submodular S) (hp : ∀ I, 0 ≤ S I)
    (ha : Window A) (hb : Window B) :
    0 ≤ mutualCost S A B :=
  sub_nonneg.mpr ((le_add_of_nonneg_left (average_nonneg hp _)).trans
    (average_submodular hs ha hb))

theorem mutual_comm (S : Finset Site → ℝ) (A B : Set ℂ) :
    mutualCost S A B = mutualCost S B A := by
  rw [mutualCost, mutualCost, add_comm, union_comm]

private theorem enlarge (hs : Submodular S) (ha : Window A) (hb : Window B)
    (hp : Window P) (hu : A ⊆ P) (hd : Disjoint P B) :
    mutualCost S A B ≤ mutualCost S P B := by
  have h := average_submodular hs (ha.union hb) hp
  have h₁ : (A ∪ B) ∩ P = A := by
    rw [union_inter_distrib_right, inter_eq_left.mpr hu,
      disjoint_iff_inter_eq_empty.mp hd.symm, union_empty]
  have h₂ : A ∪ B ∪ P = P ∪ B := by
    rw [union_right_comm, union_eq_right.mpr hu]
  rw [h₁,h₂] at h
  unfold mutualCost
  linarith only [h]

theorem mutual_mono (hs : Submodular S) (ha : Window A) (hb : Window B)
    (hp : Window P) (hq : Window Q) (hu : A ⊆ P) (hv : B ⊆ Q) (hd : Disjoint P Q) :
    mutualCost S A B ≤ mutualCost S P Q := by
  refine (enlarge hs ha hb hp hu (hd.mono_right hv)).trans ?_
  rw [mutual_comm S P B, mutual_comm S P Q]
  exact enlarge hs hb hp hq hv hd.symm

theorem window_preimage_add (v : ℂ) (ha : Window A) :
    Window ((fun z => v + z) ⁻¹' A) := by
  refine ⟨ha.measurable.preimage (measurable_const.add measurable_id), ?_⟩
  obtain ⟨R,hR⟩ := ha.bounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨R + ‖v‖, ?_⟩
  intro z hz
  have ht := norm_sub_le (v + z) v
  rw [add_sub_cancel_left] at ht
  exact ht.trans (add_le_add (hR _ hz) le_rfl)

theorem mutual_move (hs : Submodular S) (ht : TranslationInvariant S) (v : ℂ)
    (ha : Window A) (hb : Window B) (hp : Window P) (hq : Window Q)
    (hu : ∀ z ∈ A, v + z ∈ P) (hv : ∀ z ∈ B, v + z ∈ Q) (hd : Disjoint P Q) :
    mutualCost S A B ≤ mutualCost S P Q := by
  let f := fun z : ℂ => v + z
  have hp' := window_preimage_add v hp
  have hq' := window_preimage_add v hq
  have he : mutualCost S (f ⁻¹' P) (f ⁻¹' Q) = mutualCost S P Q := by
    unfold mutualCost
    rw [average_translate ht hp hp' v (fun _ => Iff.rfl),
      average_translate ht hq hq' v (fun _ => Iff.rfl),
      average_translate ht (hp.union hq) (hp'.union hq') v (fun _ => Iff.rfl)]
  exact (mutual_mono hs ha hb hp' hq' (fun _ hi => hu _ hi) (fun _ hi => hv _ hi)
    (hd.preimage f)).trans_eq he

/-- The two contributions after separating the bottom by purity.
Only the upper and lower finite windows occur in the difference. -/
theorem split (S : Finset Site → ℝ) (U B D V : Set ℂ) :
    average S (U ∪ B) + average S (U ∪ D) - average S B - average S D =
      (average S (U ∪ B) + average S (U ∪ (D ∪ V)) - average S B - average S (D ∪ V)) +
      (mutualCost S (D ∪ U) V - mutualCost S D V) := by
  rw [mutualCost, mutualCost, union_comm D U, union_assoc U D V]
  ring

end UniqueCFT.Entropy.Sweep.Column
end
