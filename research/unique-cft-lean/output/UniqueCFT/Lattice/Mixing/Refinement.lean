module

public import UniqueCFT.Analysis.OddsHellinger
public import UniqueCFT.Lattice.Mixing.Pattern
import Mathlib.Tactic.Ring

/-!
# Revealing one spin patch in a pinned law

For each value of the old record, the centered comparison controls the
conditional probabilities of every new pattern. The Hellinger estimate
charges ε² in total, including when old records have zero probability.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open scoped Classical

variable {V α : Type*} [Fintype α]

/-- Joint versus product Hellinger distance for a spin pattern and a label. -/
def recordGap (μ : Set (V → Bool) → ℝ) (S : Finset V)
    (Y : (V → Bool) → α) : ℝ :=
  ∑ s, ∑ y, Hellinger.gap (μ (patternEvent S s ∩ {σ | Y σ = y}))
    (μ (patternEvent S s) * μ {σ | Y σ = y})

variable [Fintype V] (J : V → V → ℝ) (g : V → ℝ) (K : Finset V) (w : ↥K → Bool)
  (A B S T : Finset V) (Y : (V → Bool) → α) {ε : ℝ}

lemma pinned_joint_total :
    (∑ s, ∑ y, pinnedProb J g K w (patternEvent S s ∩ {σ | Y σ = y})) = 1 := by
  rw [Finset.sum_comm]
  simp_rw [pinnedProb_sum_pattern]
  exact pinnedProb_label_total J g K w Y

lemma pinned_product_total :
    (∑ s, ∑ y, pinnedProb J g K w (patternEvent S s) * pinnedProb J g K w {σ | Y σ = y}) =
      1 := by
  simp_rw [← Finset.mul_sum, pinnedProb_label_total J g K w Y, mul_one]
  exact pinnedProb_pattern_total J g K w S

lemma recordGap_empty : recordGap (pinnedProb J g K w) ∅ Y = 0 := by
  simp [recordGap, patternEvent_empty, pinnedProb_univ, Hellinger.gap]

private lemma scale_refinement {p a b c d : ℝ} (hd : 0 ≤ d)
    (h : |p * c - a * b| ≤ ε * (a * b)) :
    |p * (c * d) - a * d * b| ≤ ε * (a * d * b) := by
  rw [show p * (c * d) - a * d * b = (p * c - a * b) * d by ring,
    abs_mul, abs_of_nonneg hd, mul_right_comm a d, ← mul_assoc ε]
  exact mul_le_mul_of_nonneg_right h hd

omit [Fintype α] in
private lemma recordGap_atom (hB : B ⊆ S) (hY : ∀ y, EventLocal T {σ | Y σ = y})
    (he : 0 ≤ ε) (h : ∀ f, CrossRatioBound (blockWeight J f S T) (1 + ε))
    (u : ↥A → Bool) (y : α) :
    let μ := pinnedProb J g K w
    let E := patternEvent A u
    let D := {σ | Y σ = y}
    (∑ v, Hellinger.gap (μ ((patternEvent B v ∩ E) ∩ D))
      (μ (patternEvent B v ∩ E) * μ D)) ≤
      Hellinger.gap (μ (E ∩ D)) (μ E * μ D) +
        ε ^ 2 * ((μ (E ∩ D) + μ E * μ D) / 2) := by
  intro μ E D
  apply Hellinger.refinement
  · exact fun _ => pinnedProb_nonneg _ _ _ _ _
  · exact fun _ => mul_nonneg (pinnedProb_nonneg _ _ _ _ _) (pinnedProb_nonneg _ _ _ _ _)
  · simp only [Set.inter_assoc, μ, pinnedProb_sum_pattern]
  · rw [← Finset.sum_mul, pinnedProb_sum_pattern]
  · intro v
    have hloc : EventLocal S (patternEvent B v) :=
      fun σ τ hστ => patternEvent_local B v σ τ (fun i hi => hστ i (hB hi))
    apply scale_refinement (pinnedProb_nonneg _ _ _ _ _)
    rw [Set.inter_right_comm (patternEvent B v) E D, Set.inter_comm E D]
    exact pinnedProb_record_gap J g S T K w A u hloc (hY y) he h

/-- Only the previously unseen spins `B` of a patch `S` are revealed. -/
lemma recordGap_step (hd : Disjoint A B) (hB : B ⊆ S)
    (hY : ∀ y, EventLocal T {σ | Y σ = y})
    (he : 0 ≤ ε) (h : ∀ f, CrossRatioBound (blockWeight J f S T) (1 + ε)) :
    recordGap (pinnedProb J g K w) (A ∪ B) Y ≤ recordGap (pinnedProb J g K w) A Y + ε ^ 2 := by
  let μ := pinnedProb J g K w
  let f := fun E : Set (V → Bool) =>
    ∑ y, Hellinger.gap (μ (E ∩ {σ | Y σ = y})) (μ E * μ {σ | Y σ = y})
  change (∑ s, f (patternEvent (A ∪ B) s)) ≤ _
  rw [sum_pattern_union hd]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun u _ =>
    Finset.sum_le_sum (s := Finset.univ) fun y _ => recordGap_atom J g K w A B S T Y hB hY he h u y
  apply le_trans _ (le_trans hs _)
  · refine le_of_eq (Finset.sum_congr rfl fun u _ => ?_)
    unfold f
    rw [Finset.sum_comm]
  · simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul,
      pinned_joint_total J g K w A Y, pinnedProb_pattern_total J g K w A, pinnedProb_label_total J g K w Y]
    unfold recordGap
    exact le_of_eq (by ring)

end UniqueCFT.Mixing

end
