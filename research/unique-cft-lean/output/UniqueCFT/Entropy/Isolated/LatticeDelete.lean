module

public import UniqueCFT.Entropy.SweepSample
import Mathlib.Tactic.Linarith

/-! Deleting marked sets on the shared lattice. All inequalities are
for the same sample-averaged entropy. Neither the increment nor the
entropy is assumed nonnegative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Sweep Set

def eraseCost (S : Finset Site → ℝ) (A X : Set ℂ) :=
  average S A - average S (A \ X)

def series (X : ℕ → Set ℂ) (n : ℕ) : Set ℂ := ⋃ i ∈ Finset.range n, X i

variable {S : Finset Site → ℝ} {T U X Y : Set ℂ}

@[simp] theorem series_zero (A : ℕ → Set ℂ) : series A 0 = ∅ := by simp [series]

theorem series_succ (A : ℕ → Set ℂ) (n : ℕ) : series A (n+1) = series A n ∪ A n := by
  rw [series,Finset.range_add_one,Finset.set_biUnion_insert,union_comm]
  rfl

theorem mem_series {A : ℕ → Set ℂ} {n : ℕ} {z : ℂ} :
    z ∈ series A n ↔ ∃ i < n, z ∈ A i := by
  simp [series]

theorem window_series {A : ℕ → Set ℂ} (h : ∀ i, Window (A i)) (n : ℕ) :
    Window (series A n) := by
  induction n with
  | zero => simp only [series_zero]; exact ⟨MeasurableSet.empty,by simp⟩
  | succ n ih => rw [series_succ]; exact ih.union (h n)

theorem eraseCost_union (S : Finset Site → ℝ) (U X Y : Set ℂ) :
    eraseCost S U (X ∪ Y) = eraseCost S U X + eraseCost S (U \ X) Y := by
  rw [eraseCost,eraseCost,eraseCost,sdiff_sdiff_left]
  ring

theorem eraseCost_anti (hs : Submodular S) (hT : Window T) (hU : Window U) (hX : Window X)
    (htu : T ⊆ U) (hxt : X ⊆ T) : eraseCost S U X ≤ eraseCost S T X := by
  have he : T ∩ (U \ X) = T \ X := by
    ext z
    simp only [mem_inter_iff,mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,htu h.1,h.2⟩⟩
  have hf : T ∪ (U \ X) = U := by
    refine Subset.antisymm (union_subset htu sdiff_subset) ?_
    intro z hz
    exact or_iff_not_imp_left.mpr fun hn => ⟨hz,fun hx => hn (hxt hx)⟩
  have h := average_submodular hs hT (hU.sdiff hX)
  rw [he,hf] at h
  unfold eraseCost
  linarith only [h]

theorem eraseCost_mono (hs : Submodular S) (hT : Window T) (hU : Window U) (hX : Window X)
    (hY : Window Y) (htu : T ⊆ U) (hxy : X ⊆ Y) (hyt : Y ⊆ T) :
    eraseCost S T X - eraseCost S U X ≤ eraseCost S T Y - eraseCost S U Y := by
  have he : (T \ X) ∩ (U \ Y) = T \ Y := by
    ext z
    exact ⟨fun h => ⟨h.1.1,h.2.2⟩,fun h => ⟨⟨h.1,fun hx => h.2 (hxy hx)⟩,htu h.1,h.2⟩⟩
  have hf : (T \ X) ∪ (U \ Y) = U \ X := by
    refine Subset.antisymm (union_subset (sdiff_subset_sdiff htu Subset.rfl)
      (sdiff_subset_sdiff Subset.rfl hxy)) ?_
    rintro z ⟨hz,hn⟩
    exact or_iff_not_imp_right.mpr fun hh =>
      ⟨hyt (of_not_not fun hy => hh ⟨hz,hy⟩),hn⟩
  have h := average_submodular hs (hT.sdiff hX) (hU.sdiff hY)
  rw [he,hf] at h
  unfold eraseCost
  linarith only [h]

end UniqueCFT.Entropy.Isolated
end
