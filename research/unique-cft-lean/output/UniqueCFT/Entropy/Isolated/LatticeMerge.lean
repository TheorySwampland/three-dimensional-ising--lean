module

public import UniqueCFT.Entropy.Isolated.LatticeDelete
import Mathlib.Tactic.Linarith

/-! Finite single-color deletion on the common lattice. Removing the
marks leaves each overlap unchanged. For the upper comparison, only
avoidance of earlier marks by the later windows is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Set Sweep

variable {S : Finset Site → ℝ} {A B X T : ℕ → Set ℂ} {U : Set ℂ} {D : ℝ} {n : ℕ}

private theorem erased_merge {P Q Y Z : Set ℂ} (hy : Disjoint Y Q) (hz : Disjoint Z P) :
    (P \ Y) ∩ (Q \ Z) = P ∩ Q ∧ (P \ Y) ∪ (Q \ Z) = (P ∪ Q) \ (Y ∪ Z) := by
  constructor
  · refine Subset.antisymm (inter_subset_inter sdiff_subset sdiff_subset) ?_
    rintro z ⟨hp,hq⟩
    exact ⟨⟨hp,fun h => disjoint_left.mp hy h hq⟩,hq,fun h => disjoint_left.mp hz h hp⟩
  · ext z
    constructor
    · rintro (⟨hp,hn⟩ | ⟨hq,hn⟩)
      · exact ⟨.inl hp,fun h => h.elim hn (fun he => disjoint_left.mp hz he hp)⟩
      · exact ⟨.inr hq,fun h => h.elim (fun he => disjoint_left.mp hy he hq) hn⟩
    · rintro ⟨hp | hq,hn⟩
      · exact .inl ⟨hp,fun h => hn (.inl h)⟩
      · exact .inr ⟨hq,fun h => hn (.inr h)⟩

theorem erased_average (hs : Submodular S)
    (hA : ∀ i, Window (A i)) (hX : ∀ i, Window (X i))
    (hAX : ∀ i j, i ≠ j → Disjoint (X i) (A j))
    (hT : ∀ k > 0, series A k = T k)
    (hd : ∀ k > 0, average S (T k ∩ A k) = D) (hn : 0 < n) :
    average S (T n \ series X n) + ((n-1:ℕ):ℝ)*D ≤
      ∑ i ∈ Finset.range n, average S (A i \ X i) := by
  induction n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n ih =>
    rcases n.eq_zero_or_pos with h | h
    · subst n
      rw [← hT _ hn]
      simp [series_succ]
    have hp : Disjoint (series X n) (A n) := by
      apply disjoint_left.mpr
      intro z hz ha
      obtain ⟨i,hi,hx⟩ := mem_series.mp hz
      exact disjoint_left.mp (hAX i n hi.ne) hx ha
    have hq : Disjoint (X n) (series A n) := by
      apply disjoint_left.mpr
      intro z hx hz
      obtain ⟨i,hi,ha⟩ := mem_series.mp hz
      exact disjoint_left.mp (hAX n i hi.ne') hx ha
    obtain ⟨he,hf⟩ := erased_merge hp hq
    have hm := average_submodular hs ((window_series hA n).sdiff (window_series hX n))
      ((hA n).sdiff (hX n))
    rw [he,hf,← series_succ,← series_succ,hT n h,hT _ hn,hd n h] at hm
    have hu := ih h
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h.ne'),Nat.cast_one] at hu
    rw [Nat.succ_sub_one, Finset.sum_range_succ]
    linarith only [hm,hu]

theorem deletion_bound (hs : Submodular S)
    (hA : ∀ i, Window (A i)) (hX : ∀ i, Window (X i))
    (hAX : ∀ i j, i ≠ j → Disjoint (X i) (A j))
    (hT : ∀ k > 0, series A k = T k) (_he : ∀ i, X i ⊆ A i)
    (hd : ∀ k > 0, average S (T k ∩ A k) = D) (hn : 0 < n) :
    (∑ i ∈ Finset.range n, eraseCost S (A i) (X i)) ≤
      eraseCost S (T n) (series X n) + (∑ i ∈ Finset.range n, average S (A i)) -
        average S (T n) - ((n-1:ℕ):ℝ)*D := by
  unfold eraseCost
  rw [Finset.sum_sub_distrib]
  linarith only [erased_average hs hA hX hAX hT hd hn]

theorem deletion_upper (hs : Submodular S)
    (hB : ∀ i, Window (B i)) (hX : ∀ i, Window (X i)) (hU : Window U)
    (hXB : ∀ i, X i ⊆ B i) (n : ℕ) (hBU : ∀ i < n, B i ⊆ U)
    (hd : ∀ i j, i < j → Disjoint (X i) (B j)) :
    eraseCost S U (series X n) ≤ ∑ i ∈ Finset.range n, eraseCost S (B i) (X i) := by
  induction n with
  | zero => simp [eraseCost]
  | succ n ih =>
    have hi : B n ⊆ U \ series X n := by
      intro z hz
      refine ⟨hBU _ (Nat.lt_succ_self _) hz,fun he => ?_⟩
      obtain ⟨j,hj,hm⟩ := mem_series.mp he
      exact disjoint_left.mp (hd _ _ hj) hm hz
    rw [series_succ,eraseCost_union,Finset.sum_range_succ]
    exact add_le_add (ih (fun _ h => hBU _ (Nat.lt_succ_of_lt h)))
      (eraseCost_anti hs (hB n) (hU.sdiff (window_series hX n)) (hX n) hi (hXB n))

end UniqueCFT.Entropy.Isolated
end
