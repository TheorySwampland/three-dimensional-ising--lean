module

public import UniqueCFT.Entropy.Repair.Score
public import UniqueCFT.Entropy.SweepOrder

/-! Lower and upper pressure tests of an arbitrary change of window.
The two regions need not be nested. The intersection is the common
conditioning region for the two one-sided comparisons. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Sweep Set MeasureTheory Filter

variable {A B : Set ℂ} {S : Finset Site → ℝ} {M : ℝ}

theorem score_bracket (hs : Submodular S) (ht : TranslationInvariant S)
    (ha : Window A) (hb : Window B) (hab : A ⊆ B) (ω : Circle × ℂ) :
    scoreSum (score S B) (B \ A) ω ≤ S (sites ω B) - S (sites ω A) ∧
      S (sites ω B) - S (sites ω A) ≤ scoreSum (score S A) (B \ A) ω := by
  have hi := sites_mono hb.bounded hab ω
  rw [sum_eq ht ha, sum_eq ht hb, sites_sdiff hb.bounded ha.bounded]
  let X := sites ω B \ sites ω A
  have he : sites ω A ∪ X = sites ω B := Finset.union_sdiff_of_subset hi
  have hu := hs.sweep_le (show Disjoint X (sites ω A) from Finset.sdiff_disjoint)
    (fun _ => (0 : ℝ)) (fun i => (sites ω A).erase i)
    (fun _ _ => Finset.erase_subset _ _ |>.trans Finset.subset_union_left)
  have hl := hs.le_sweep X (sites ω A) (fun _ => (0 : ℝ)) (fun i => (sites ω B).erase i)
    (by
      intro i hi' j hj
      rw [Finset.mem_erase]
      rcases Finset.mem_union.mp hj with hh | hh
      · exact ⟨fun heq => (Finset.mem_sdiff.mp hi').2 (heq ▸ hh), hi hh⟩
      obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hh).1
      exact ⟨hne, (Finset.mem_sdiff.mp hj').1⟩)
    (fun _ _ => Finset.notMem_erase _ _)
  rw [he] at hu hl
  exact ⟨hl, hu⟩

theorem nested (hs : Submodular S) (ht : TranslationInvariant S) (hm : SiteBound S M)
    (ha : Window A) (hb : Window B) (hab : A ⊆ B) :
    (∫ z in B \ A, pressure S B z) ≤ Sweep.average S B - Sweep.average S A ∧
      Sweep.average S B - Sweep.average S A ≤ ∫ z in B \ A, pressure S A z := by
  have hw := hb.sdiff ha
  have hi := (integrable_sites S hb).sub (integrable_sites S ha)
  have hu := integrable_scoreSum (measurable_score S ha) (score_bound hm A) hw
  have hl := integrable_scoreSum (measurable_score S hb) (score_bound hm B) hw
  have h₁ := integral_mono hl hi (fun ω => (score_bracket hs ht ha hb hab ω).1)
  have h₂ := integral_mono hi hu (fun ω => (score_bracket hs ht ha hb hab ω).2)
  rw [integral_scoreSum (measurable_score S hb) (score_bound hm B) hw] at h₁
  rw [integral_scoreSum (measurable_score S ha) (score_bound hm A) hw] at h₂
  unfold Sweep.average
  rw [← integral_sub (integrable_sites S hb) (integrable_sites S ha)]
  exact ⟨h₁, h₂⟩

/-- Signed gain with one pressure on the added part and a second
pressure on the deleted part. -/
def gain (S : Finset Site → ℝ) (A B P Q : Set ℂ) (z : ℂ) : ℝ :=
  (B \ A).indicator (pressure S P) z - (A \ B).indicator (pressure S Q) z

theorem gain_bound (hm : SiteBound S M) (A B P Q : Set ℂ) (z : ℂ) :
    |gain S A B P Q z| ≤ M := by
  by_cases ha : z ∈ A
  · by_cases hb : z ∈ B
    · simpa [gain, ha, hb] using ((abs_nonneg _).trans (hm 0 ∅))
    simpa [gain, ha, hb] using pressure_bound hm Q z
  by_cases hb : z ∈ B
  · simpa [gain, ha, hb] using pressure_bound hm P z
  simpa [gain, ha, hb] using ((abs_nonneg _).trans (hm 0 ∅))

variable {P Q : Set ℂ}

theorem measurable_gain (S : Finset Site → ℝ) (ha : Window A) (hb : Window B)
    (hp : Window P) (hq : Window Q) : Measurable (gain S A B P Q) :=
  ((measurable_pressure S hp).indicator (hb.sdiff ha).measurable).sub
    ((measurable_pressure S hq).indicator (ha.sdiff hb).measurable)

theorem gain_integral (hm : SiteBound S M) (ha : Window A) (hb : Window B)
    (hp : Window P) (hq : Window Q) :
    (∫ z, gain S A B P Q z) =
      (∫ z in B \ A, pressure S P z) - ∫ z in A \ B, pressure S Q z := by
  unfold gain
  rw [integral_sub
    ((pressure_integrable hm hp (hb.sdiff ha)).integrable_indicator (hb.sdiff ha).measurable)
    ((pressure_integrable hm hq (ha.sdiff hb)).integrable_indicator (ha.sdiff hb).measurable),
    integral_indicator (hb.sdiff ha).measurable, integral_indicator (ha.sdiff hb).measurable]

/-- The two-sided bound, before any limit or linearization. -/
theorem bracket (hs : Submodular S) (ht : TranslationInvariant S) (hm : SiteBound S M)
    (ha : Window A) (hb : Window B) :
    (∫ z, gain S A B B (A ∩ B) z) ≤ Sweep.average S B - Sweep.average S A ∧
      Sweep.average S B - Sweep.average S A ≤ ∫ z, gain S A B (A ∩ B) A z := by
  have hu := nested hs ht hm (ha.inter hb) hb inter_subset_right
  have hv := nested hs ht hm (ha.inter hb) ha inter_subset_left
  rw [show B \ (A ∩ B) = B \ A by ext; simp] at hu
  rw [show A \ (A ∩ B) = A \ B by ext; simp] at hv
  rw [gain_integral hm ha hb hb (ha.inter hb), gain_integral hm ha hb (ha.inter hb) ha]
  constructor
  · linarith only [hu.1, hv.2]
  linarith only [hu.2, hv.1]

end UniqueCFT.Entropy.Repair
end
